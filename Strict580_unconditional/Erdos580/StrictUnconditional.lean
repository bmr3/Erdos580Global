import Erdos580.ConnectorPaths

namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false

/-- Count the original leaves exactly (for the nontrivial tree regime). -/
theorem omittedLeaves_card_le {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (_hT : T.IsTree) (_hm : 3 ≤ Fintype.card W) (A : Finset W) :
    (omittedLeaves T A).card ≤ Fintype.card W-(internalSet T).card := by
  classical
  have hsub : omittedLeaves T A ⊆ (internalSet T)ᶜ := by
    intro v hv
    have h := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
    rw [neighbors_eq_neighborFinset,SimpleGraph.card_neighborFinset_eq_degree] at h
    apply Finset.mem_compl.mpr
    intro hn
    have hh : 2 ≤ T.degree v := (Finset.mem_filter.mp hn).2
    omega
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_compl (s := internalSet T))

/-- Extend the occupied subtree using paths of length at most 20000. Each
extension consumes at most nine reserve vertices. Short extensions end at
distinct original leaves. -/
theorem residual_tree_embedding (k m : Nat) (hm : 3≤m) (hmk : m≤k)
    (hsize : 1500000*m≤1000001*k)
    (G : SimpleGraph (Fin (2*k))) (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (L J R : Finset (Fin (2*k))) (hL : L.card=k)
    (hdeg : ∀ v∈L, (neighbors G v).card=k)
    (hJ : J⊆L) (hJsize : 9999*k≤10000*J.card)
    (hk : 4000000≤k) (hr : 500000*(m-(internalSet T).card+6)≤k)
    (hR : R⊆J) (hRc : R.card=J.card/25)
    (hRmin : ∀ v∈J,29*R.card≤100*cutDegree G R v)
    (hRlo : ∀ v∈J∪usableLow G L J,3*R.card≤100*cutDegree G R v)
    (hRd : 325*R.card*R.card≤1000*edgeCount (G.induce (R : Set (Fin (2*k))))) :
    Contains G T := by
  classical
  let H := J∪usableLow G L J
  let pot := fun A : Finset (Fin m) => (m-A.card)/20000+(omittedLeaves T A).card
  have go : ∀ n : Nat, ∀ A : Finset (Fin m), m-A.card=n →
      (T.induce (A : Set (Fin m))).Connected →
      ∀ f : Fin m → Fin (2*k), PartialCopy G T A f →
      A.image f⊆H → (A.image f∩R).card+9*pot A≤R.card/50 →
      Contains G T := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hn hA f hf hfH hbudget
      by_cases hfull : A=univ
      · subst A
        exact ⟨f,fun x y he => hf.inj (Finset.mem_univ x) (Finset.mem_univ y) he,
          fun x y he => hf.edges x (Finset.mem_univ x) y (Finset.mem_univ y) he⟩
      have hAnonempty : A.Nonempty := by
        obtain ⟨v⟩ := hA.nonempty
        exact ⟨v.val,v.property⟩
      obtain ⟨a,ha,x,hx,hax⟩ := outgoing_edge T hT A hAnonempty hfull
      obtain ⟨c,P,hc,hend⟩ := fill_step T hT A 20000 (start_step T hT A hA a x ha hx hax) (by omega)
      let A' := P.toPathStep.enlarged
      have hsub : A⊆A' := Finset.subset_union_left
      have hdis : Disjoint A (univ.image P.w) := by
        apply Finset.disjoint_left.mpr
        intro y hy hz
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
        exact P.fresh i hy
      have hcard : A'.card=A.card+c+1 := by
        change (A∪univ.image P.w).card=_
        rw [Finset.card_union_of_disjoint hdis,Finset.card_image_of_injective _ P.inj,Finset.card_univ,Fintype.card_fin]
        omega
      have hcardle : A'.card≤m := by simpa using Finset.card_le_univ A'
      have hleafsub : omittedLeaves T A'⊆omittedLeaves T A := by
        intro v hv
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1,fun h => (Finset.mem_sdiff.mp hv).2 (hsub h)⟩
      have hleafle := Finset.card_le_card hleafsub
      have hpot : pot A'+1≤pot A := by
        dsimp [pot]
        rcases hend with he | he
        · omega
        · let y := P.w (Fin.last c)
          have hyA : y∉A := P.fresh _
          have hy' : y∈A' := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hyold : y∈omittedLeaves T A :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,hyA⟩
          have hynew : y∉omittedLeaves T A' := fun h => (Finset.mem_sdiff.mp h).2 hy'
          have hlt : (omittedLeaves T A').card<(omittedLeaves T A).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hleafsub,fun h => hynew (h.symm ▸ hyold)⟩)
          omega
      have hxH : f P.root∈H := hfH (Finset.mem_image_of_mem _ P.root_mem)
      have hUcard : (A.image f).card≤m := (Finset.card_image_le.trans (by simpa using Finset.card_le_univ A))
      obtain ⟨Q,hQ⟩ := fresh_path_residual G L J R (A.image f) k (by simp) hL hdeg hJ hJsize
        (by omega) hR hRc hk hRmin hRlo hRd (by omega) (f P.root) hxH c hc
      have hd : Disjoint (H\A.image f) (A.image f) := Finset.disjoint_left.mpr (fun v hv hv' => (Finset.mem_sdiff.mp hv).2 hv')
      obtain ⟨g,hg,_,himg⟩ := extend_path_copy G T A f hf P.toPathStep (H\A.image f) Q hd
      have hgH : A'.image g⊆H := by
        rw [himg]
        apply Finset.union_subset hfH
        intro v hv
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_sdiff.mp (Q.mem i)).1
      have hgcost : (A'.image g∩R).card≤(A.image f∩R).card+9 := by
        rw [himg,Finset.union_inter_distrib_right]
        exact (Finset.card_union_le _ _).trans (by omega)
      exact ih (m-A'.card) (by omega) A' rfl P.connected g hg hgH (by omega)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0<R.card by omega)
  let w : Fin m := ⟨0,by omega⟩
  let A : Finset (Fin m) := {w}
  have hAconn : (T.induce (A : Set (Fin m))).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨w,Finset.mem_singleton_self _⟩,?_⟩
    intro x
    have he : x=⟨w,Finset.mem_singleton_self _⟩ := Subtype.ext (Finset.mem_singleton.mp x.property)
    subst x
    exact SimpleGraph.Reachable.refl _
  let f : Fin m → Fin (2*k) := fun _ => v
  have hf : PartialCopy G T A f := by
    refine ⟨?_,?_⟩
    · intro a ha b hb _
      exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
    · intro a ha b hb hab
      exact False.elim (hab.ne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm))
  have hfH : A.image f⊆H := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_union_left _ (hR hv)
  have hleaf := omittedLeaves_card_le T hT (by simpa using hm) A
  simp only [Fintype.card_fin] at hleaf
  have hAc : A.card=1 := Finset.card_singleton _
  have hcost : (A.image f∩R).card≤1 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (Finset.card_image_le.trans_eq hAc)
  apply go (m-A.card) A rfl hAconn f hf hfH
  dsimp [pot]
  omega

/-- Unconditional strict improvement of the two-thirds coefficient, for every
even order. No cycle theorem and no probabilistic hypothesis appear. -/
theorem median_tree_even_strict (k m : Nat) (hk : 0<k) (hm : 1≤m) (hmk : m≤k)
    (hsize : 1500000*m≤1000001*k)
    (G : SimpleGraph (Fin (2*k))) (hG : k≤(high G k).card)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) : Contains G T := by
  classical
  by_cases hm3 : m<3
  · exact median_tree_even_two_thirds k m hk hm hmk (by omega) G hG T hT
  by_contra hf
  obtain ⟨G',hGG,hfree,hcard,hdegrees,hind⟩ := normalize_counterexample G k m hk hmk T hG hf
  obtain ⟨hr,hkbig,J,hJ,hJsize,hmin,hdense⟩ :=
    strict_counterexample_core k m hk (by omega) hmk hsize G' T hT (high G' k) hcard hdegrees
      (fun x hx y hy => hind x y (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy)) hfree
  let L := high G' k
  let H := J∪usableLow G' L J
  have hJcard : J.card≤k := (Finset.card_le_card hJ).trans_eq hcard
  have hlo : ∀ v∈H,5*J.card≤100*cutDegree G' J v := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · have hh := hmin v h
      omega
    · have hh := (Finset.mem_filter.mp h).2
      omega
  obtain ⟨R,hR,hRc,hRmin,hRlo,hRd⟩ := reserve_exists G' J H k (by simp) hkbig hJcard hJsize
    Finset.subset_union_left hmin hlo hdense
  exact hfree (residual_tree_embedding k m (by omega) hmk hsize G' T hT L J R hcard hdegrees
    hJ hJsize hkbig hr hR hRc hRmin hRlo hRd)

/-- Literal median-degree hypothesis, all n, strict coefficient.
The inequality is equivalent to m ≤ (2/3 + 1/1500000) floor(n/2). -/
theorem median_tree_all_orders_strict
    (n m : Nat) (hm : 1≤m) (hmk : m≤n/2)
    (hsize : 1500000*m≤1000001*(n/2))
    (G : SimpleGraph (Fin n)) (hG : (n+1)/2≤(high G ((n+1)/2)).card)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) : Contains G T := by
  generalize hkdef : n/2=k at *
  have hk : 0<k := by omega
  have hn : n=2*k ∨ n=2*k+1 := by omega
  rcases hn with hn | hn
  · subst n
    exact median_tree_even_strict k m hk hm hmk hsize G
      (by simpa only [show (2*k+1)/2=k by omega] using hG) T hT
  · subst n
    let G' : SimpleGraph (Fin (2*k)) := G.comap Fin.castSucc
    have hhigh : k+1≤(high G (k+1)).card := by
      simpa only [show (2*k+1+1)/2=k+1 by omega] using hG
    have hdel := high_delete_last (k:=k) G
    have hG' : k≤(high G' k).card := by
      change k≤(high (G.comap Fin.castSucc) k).card
      omega
    obtain ⟨f,hf,ha⟩ := median_tree_even_strict k m hk hm hmk hsize G' hG' T hT
    exact ⟨Fin.castSucc∘f,(Fin.castSucc_injective _).comp hf,fun _ _ h => ha h⟩

/-- No auxiliary size restriction: m ≤ floor(n/2) follows from the strict coefficient. -/
theorem median_tree_all_orders_strict_literal
    (n m : Nat) (hm : 1≤m)
    (hsize : 1500000*m≤1000001*(n/2))
    (G : SimpleGraph (Fin n)) (hG : (n+1)/2≤(high G ((n+1)/2)).card)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) : Contains G T :=
  median_tree_all_orders_strict n m hm (by omega) hsize G hG T hT

/-- Preserve the previously verified additive range as well as the strict
linear range, with no loss at small orders. -/
theorem median_tree_all_orders_combined
    (n m : Nat) (hm : 1≤m) (hmk : m≤n/2)
    (hsize : 3*m≤2*(n/2)+7 ∨ 1500000*m≤1000001*(n/2))
    (G : SimpleGraph (Fin n)) (hG : (n+1)/2≤(high G ((n+1)/2)).card)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) : Contains G T := by
  rcases hsize with h | h
  · exact median_tree_all_orders_two_thirds n m hm hmk h G hG T hT
  · exact median_tree_all_orders_strict_literal n m hm h G hG T hT

/-- The strict linear range eventually exceeds even the additive buffer. -/
theorem strict_range_witness (k : Nat) (hk : 6000000≤k) :
    let m := 1000001*k/1500000
    1≤m ∧ m≤k ∧ 1500000*m≤1000001*k ∧ 2*k+7<3*m := by
  dsimp
  omega

#print axioms median_tree_all_orders_combined
#print axioms strict_range_witness
#print axioms median_tree_all_orders_strict_literal
#print axioms residual_tree_embedding
#print axioms median_tree_even_strict
#print axioms median_tree_all_orders_strict
end Erdos580
