import Erdos580.HighCorePeeling

namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

/-- Every leaf in a connected graph on at least three vertices has a nonleaf parent. -/
theorem leaf_parent_nonleaf {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hm : 3 ≤ Fintype.card W) {x p : W} (hxp : T.Adj x p)
    (hx : ∀ y, T.Adj x y → y = p) : 2 ≤ T.degree p := by
  classical
  by_contra hn
  have hp : T.degree p = 1 := by
    have := hxp.degree_pos_right
    omega
  obtain ⟨z, hpz, hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hp
  have hz : x = z := hu x hxp.symm
  subst z
  have hpair : ∀ {u v : W}, T.Adj u v → u ∈ ({x,p} : Finset W) → v ∈ ({x,p} : Finset W) := by
    intro u v huv h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
    rcases h with rfl | rfl
    · exact Or.inr (hx _ huv)
    · exact Or.inl (hu _ huv)
  have hw : ∀ (y : W), y ∈ ({x,p} : Finset W) := by
    intro y
    obtain ⟨w⟩ := hT.isConnected.preconnected x y
    have go : ∀ {a b : W} (w : T.Walk a b), a ∈ ({x,p} : Finset W) → b ∈ ({x,p} : Finset W) := by
      intro a b w
      induction w with
      | nil => exact id
      | cons h _ ih => intro ha; exact ih (hpair h ha)
    exact go w (by simp)
  have hfull : ({x,p} : Finset W) = univ := Finset.eq_univ_of_forall hw
  have hc : ({x,p} : Finset W).card ≤ 2 := by simp [hxp.ne]
  rw [hfull, Finset.card_univ] at hc
  omega

/-- The actual set of vertices of degree at least two. -/
noncomputable def internalSet {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) : Finset W := by
  classical
  exact univ.filter (fun x => 2 ≤ T.degree x)

/-- Removing all leaves gives a nonempty induced tree and restores by LeafCore. -/
theorem internalSet_leafCore {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) (hT : T.IsTree) (hm : 3 ≤ Fintype.card W) :
    LeafCore T (internalSet T) ∧ (T.induce (internalSet T : Set W)).IsTree ∧
      1 ≤ (internalSet T).card ∧ (internalSet T).card + 2 ≤ Fintype.card W := by
  classical
  haveI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let A := internalSet T
  have hA : ∀ x : W, x ∈ A ↔ 2 ≤ T.degree x := by intro x; simp [A,internalSet]
  have hpos : ∀ x : W, 1 ≤ T.degree x := by
    intro x
    have := T.minDegree_le_degree x
    rw [hT.minDegree_eq_one_of_nontrivial] at this
    exact this
  have hleaf : ∀ x ∉ A, T.degree x = 1 := by
    intro x hx
    have := hpos x
    have hlt : ¬ 2 ≤ T.degree x := fun h => hx ((hA x).2 h)
    omega
  have hcore : LeafCore T A := by
    intro x hx
    obtain ⟨p,hxp,hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hleaf x hx)
    exact ⟨p,(hA p).2 (leaf_parent_nonleaf T hT hm hxp hu),hu⟩
  obtain ⟨x,hx⟩ := hT.exists_vert_degree_one_of_nontrivial
  have hnx : x ∉ A := by intro h; have := (hA x).1 h; omega
  obtain ⟨p,hp,_⟩ := hcore x hnx
  have hpositive : 1 ≤ A.card := Finset.card_pos.mpr ⟨p,hp⟩
  have hpre : (T.induce (A : Set W)).Preconnected := by
    apply hT.isConnected.preconnected.induce_of_degree_eq_one
    intro v hv
    obtain ⟨p,_,hu⟩ := hcore v hv
    intro a ha b hb
    exact (hu a ha).trans (hu b hb).symm
  letI : Nonempty (A : Set W) := ⟨⟨p,hp⟩⟩
  have ht : (T.induce (A : Set W)).IsTree :=
    ⟨⟨hpre⟩, hT.IsAcyclic.induce _⟩
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hedge := hT.card_edgeFinset
  have h1 : (∑ v ∈ A, (2 : Nat)) ≤ ∑ v ∈ A, T.degree v :=
    Finset.sum_le_sum (fun v hv => (hA v).1 hv)
  have h2 : (∑ v ∈ Aᶜ, T.degree v) = Aᶜ.card := by
    rw [show (∑ v ∈ Aᶜ, T.degree v) = ∑ _v ∈ Aᶜ, 1 from
      Finset.sum_congr rfl (fun v hv => hleaf v (Finset.mem_compl.mp hv))]
    simp
  have ha := Finset.sum_add_sum_compl A (fun v => T.degree v)
  have hc := Finset.card_compl (s := A)
  have hcount := Finset.card_compl_add_card A
  have h1' : 2 * A.card ≤ ∑ v ∈ A, T.degree v := by simpa [Nat.mul_comm] using h1
  refine ⟨hcore,ht,hpositive,?_⟩
  change A.card + 2 ≤ Fintype.card W
  omega

/-- Counterexample density bounds, in the actual normalized host. -/
theorem normalized_core_bounds (k m : Nat) (hk : 0 < k) (hm : 3 ≤ m) (hmk : m ≤ k)
    (G : SimpleGraph (Fin (2*k))) (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (L : Finset (Fin (2*k))) (hL : L.card = k)
    (hdeg : ∀ v ∈ L, (neighbors G v).card = k)
    (hind : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ G.Adj x y)
    (hfree : ¬ Contains G T) :
    let A := internalSet T
    2 ≤ A.card ∧
    k*k ≤ edgeCount (G.induce (L : Set (Fin (2*k)))) + k*(m-2) ∧
    2*edgeCount (G.induce (L : Set (Fin (2*k)))) ≤ (A.card-2)*k ∧
    2*k + (m-A.card) + 6 ≤ 3*m := by
  classical
  let A := internalSet T
  have hm' : 3 ≤ Fintype.card (Fin m) := by simpa
  obtain ⟨hcore,hF,hApos,hAupper⟩ := internalSet_leafCore T hT hm'
  change 1 ≤ A.card at hApos
  change A.card + 2 ≤ Fintype.card (Fin m) at hAupper
  simp only [Fintype.card_fin] at hAupper
  have hd : ∀ v ∈ L, Fintype.card (Fin m) ≤ (neighbors G v).card := by
    intro v hv
    simpa [hdeg v hv] using hmk
  have hAf : ¬ Contains (G.induce (L : Set (Fin (2*k)))) (T.induce (A : Set (Fin m))) :=
    induced_core_free G T A L hcore hd hfree
  have hA2 : 2 ≤ A.card := by
    by_contra hn
    have hA1 : A.card = 1 := by omega
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < L.card by omega)
    have hsub : Fintype.card (A : Set (Fin m)) = 1 := by simpa
    letI : Subsingleton (A : Set (Fin m)) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    apply hAf
    refine ⟨fun _ => ⟨v,hv⟩,fun _ _ _ => Subsingleton.elim _ _,?_⟩
    intro u w h
    exact False.elim (h.ne (Subsingleton.elim _ _))
  have hE := (normalized_edge_counts G L k hL hdeg hind).2
  have hGbound := tree_free_edge_bound T hT (by simpa using (show 2 ≤ m by omega)) G
    (by simpa using (show 0 < 2*k by omega)) hfree
  rw [← density_edgeCount_eq_ncard] at hGbound
  simp only [Fintype.card_fin] at hGbound
  have hFbound := tree_free_edge_bound (T.induce (A : Set (Fin m))) hF (by simpa using hA2)
    (G.induce (L : Set (Fin (2*k)))) (by simpa [hL] using hk) hAf
  rw [← density_edgeCount_eq_ncard] at hFbound
  have hcA : Fintype.card (A : Set (Fin m)) = A.card := by simp
  have hcL : Fintype.card (L : Set (Fin (2*k))) = k := by simp [hL]
  rw [hcA,hcL] at hFbound
  have hlow : k*k ≤ edgeCount (G.induce (L : Set (Fin (2*k)))) + k*(m-2) := by
    nlinarith only [hE,hGbound]
  refine ⟨hA2,hlow,hFbound,?_⟩
  have hsubm : m-2+2=m := by omega
  have hsubA : A.card-2+2=A.card := by omega
  have hmul : k*(2*k + (m-A.card) + 6) ≤ k*(3*m) := by
    have h1 := congrArg (fun x : Nat => k*x) hsubm
    have h2 := congrArg (fun x : Nat => k*x) hsubA
    have h3 := congrArg (fun x : Nat => k*x) (show m-A.card+A.card=m by omega)
    simp only [Nat.mul_add] at h1 h2 h3 ⊢
    nlinarith only [hlow,hFbound,h1,h2,h3]
  exact Nat.le_of_mul_le_mul_left hmul hk

/-- Unconditional all-order improvement over the published quadratic range.
    The bound includes a finite additive buffer: 3m ≤ 2k+7. -/
theorem median_tree_even_two_thirds (k m : Nat) (hk : 0 < k) (hm : 1 ≤ m)
    (hmk : m ≤ k) (hsize : 3*m ≤ 2*k+7)
    (G : SimpleGraph (Fin (2*k))) (hG : k ≤ (high G k).card)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) : Contains G T := by
  classical
  by_cases hm1 : m = 1
  · subst m
    have hv : 0 < 2*k := by omega
    refine ⟨fun _ => ⟨0,hv⟩,fun _ _ _ => Subsingleton.elim _ _,?_⟩
    intro u v h
    exact False.elim (h.ne (Subsingleton.elim _ _))
  by_cases hm2 : m = 2
  · subst m
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (high G k).card by omega)
    have hd := (mem_high_iff G k x).mp hx
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (neighbors G x).card by omega)
    have ha := (mem_neighbors_iff G x y).mp hy
    let f : Fin 2 → Fin (2*k) := fun i => if i=0 then x else y
    refine ⟨f,?_,?_⟩
    · intro i j he
      fin_cases i <;> fin_cases j <;> simp_all [f,ha.ne,ha.ne.symm]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f,ha.symm]
  by_contra hf
  obtain ⟨H,hHG,hfree,hcard,hdegrees,hind⟩ := normalize_counterexample G k m hk hmk T hG hf
  have hb := normalized_core_bounds k m hk (by omega) hmk H T hT (high H k) hcard hdegrees
    (fun x hx y hy => hind x y (Finset.mem_compl.mp hx) (Finset.mem_compl.mp hy)) hfree
  dsimp at hb
  have hm' : 3 ≤ Fintype.card (Fin m) := by simpa using (show 3 ≤ m by omega)
  have hA := (internalSet_leafCore T hT hm').2.2.2
  simp only [Fintype.card_fin] at hA
  omega

/-- Literal vertex-form hypotheses, for every n. -/
theorem median_tree_all_orders_two_thirds (n m : Nat) (hm : 1 ≤ m)
    (hmk : m ≤ n/2) (hsize : 3*m ≤ 2*(n/2)+7)
    (G : SimpleGraph (Fin n)) (hG : (n+1)/2 ≤ (high G ((n+1)/2)).card)
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) : Contains G T := by
  generalize hkdef : n/2 = k at *
  have hk : 0 < k := by omega
  have hm' : m ≤ k := hmk
  have hs' : 3*m ≤ 2*k+7 := hsize
  have hn : n = 2*k ∨ n = 2*k+1 := by omega
  rcases hn with hn | hn
  · subst n
    have he : (2*k+1)/2 = k := by omega
    exact median_tree_even_two_thirds k m hk hm hm' hs' G (by simpa only [he] using hG) T hT
  · subst n
    let H : SimpleGraph (Fin (2*k)) := G.comap Fin.castSucc
    have hhigh : k+1 ≤ (high G (k+1)).card := by simpa only [show (2*k+1+1)/2=k+1 by omega] using hG
    have hdel := high_delete_last (k := k) G
    have hH : k ≤ (high H k).card := by
      change k ≤ (high (G.comap Fin.castSucc) k).card
      omega
    obtain ⟨f,hf,ha⟩ := median_tree_even_two_thirds k m hk hm hm' hs' H hH T hT
    exact ⟨Fin.castSucc ∘ f,(Fin.castSucc_injective _).comp hf,fun _ _ h => ha h⟩

#print axioms internalSet_leafCore
#print axioms normalized_core_bounds
#print axioms median_tree_all_orders_two_thirds
end Erdos580
