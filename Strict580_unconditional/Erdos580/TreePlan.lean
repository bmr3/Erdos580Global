import Erdos580.BlockAllocator
namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

section
variable {W : Type} [Fintype W] [DecidableEq W]

/-- An external vertex has at most one neighbor in a connected induced
subtree. Otherwise there would be two different simple paths. -/
theorem unique_parent_connected (T : SimpleGraph W) (hT : T.IsTree)
    (A : Finset W) (hA : (T.induce (A : Set W)).Connected)
    (x a b : W) (hx : x ∉ A) (ha : a ∈ A) (hb : b ∈ A)
    (hxa : T.Adj x a) (hxb : T.Adj x b) : a=b := by
  classical
  obtain ⟨p,hp⟩ := hA.exists_isPath ⟨a,ha⟩ ⟨b,hb⟩
  let e := SimpleGraph.Embedding.induce (G := T) (A : Set W)
  let q : T.Walk a b := p.map e.toHom
  have hq : q.IsPath := (SimpleGraph.Walk.map_isPath_iff_of_injective e.injective).mpr hp
  have hnot : x ∉ q.support := by
    intro hh
    rw [show q.support = p.support.map e.toHom from SimpleGraph.Walk.support_map _ _] at hh
    obtain ⟨z,_,hz⟩ := List.mem_map.mp hh
    exact hx (hz ▸ z.property)
  let q' := SimpleGraph.Walk.cons hxa q
  have hq' : q'.IsPath := hq.cons hnot
  have he := hT.IsAcyclic.path_unique (⟨q',hq'⟩ : T.Path x b) (SimpleGraph.Path.singleton hxb)
  have hlen := congrArg (fun p : T.Path x b => p.val.length) he
  change q.length+1=1 at hlen
  exact SimpleGraph.Walk.eq_of_length_eq_zero (by omega : q.length=0)

/-- Inserting a vertex adjacent to a nonempty connected induced set preserves connectedness. -/
theorem connected_insert_adj (T : SimpleGraph W) (A : Finset W)
    (hA : (T.induce (A : Set W)).Connected) (x a : W) (ha : a ∈ A)
    (hxa : T.Adj x a) : (T.induce ((insert x A : Finset W) : Set W)).Connected := by
  classical
  let B := insert x A
  have hsub : (A : Set W) ⊆ (B : Set W) := by
    intro y hy
    exact Finset.mem_insert_of_mem hy
  let e := T.induceHomOfLE hsub
  let aa : (B : Set W) := ⟨a,Finset.mem_insert_of_mem ha⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨aa,?_⟩
  intro y
  rcases Finset.mem_insert.mp y.property with hy | hy
  · have hadj : (T.induce (B : Set W)).Adj aa y := by
      change T.Adj a y.val
      rw [hy]
      exact hxa.symm
    exact hadj.reachable
  · obtain ⟨p⟩ := hA.preconnected ⟨a,ha⟩ ⟨y.val,hy⟩
    exact (p.map e.toHom).reachable

/-- A connected graph admits an outgoing edge from any nonempty proper set. -/
theorem outgoing_edge (T : SimpleGraph W) (hT : T.IsTree)
    (A : Finset W) (hA : A.Nonempty) (hproper : A ≠ univ) :
    ∃ a ∈ A, ∃ x ∉ A, T.Adj a x := by
  classical
  by_contra hn
  push_neg at hn
  obtain ⟨a,ha⟩ := hA
  have hex : ∃ b, b ∉ A := by
    by_contra hn
    push_neg at hn
    exact hproper (Finset.eq_univ_of_forall hn)
  obtain ⟨b,hb⟩ := hex
  obtain ⟨p⟩ := hT.isConnected.preconnected a b
  have go : ∀ {u v : W} (q : T.Walk u v), u ∈ A → v ∈ A := by
    intro u v q
    induction q with
    | nil => exact id
    | cons h _ ih =>
      intro hu
      apply ih
      by_contra hv
      exact hn _ hu _ hv h
  exact hb (go p ha)

/-- A path step built using actual adjacent edges of the tree. -/
structure TreeStep (T : SimpleGraph W) (A : Finset W) (c : Nat) extends PathStep T A c where
  first_adj : T.Adj root (w 0)
  next_adj : ∀ i : Fin c, T.Adj (w i.castSucc) (w i.succ)
  connected : (T.induce (toPathStep.enlarged : Set W)).Connected

/-- Start a fresh path at an edge leaving a connected induced set. -/
noncomputable def start_step (T : SimpleGraph W) (hT : T.IsTree) (A : Finset W)
    (hA : (T.induce (A : Set W)).Connected) (a x : W)
    (ha : a ∈ A) (hx : x ∉ A) (hax : T.Adj a x) : TreeStep T A 0 := by
  classical
  let w : Fin (0+1) → W := fun _ => x
  have him : (univ.image w : Finset W) = {x} := by ext y; simp [w]
  let P : PathStep T A 0 :=
    {root := a, root_mem := ha, w := w, inj := fun i j _ => Fin.ext (by omega),
     fresh := fun _ => hx, edges := by
      intro u hu v hv huv
      rw [him,Finset.mem_union,Finset.mem_singleton] at hu hv
      rcases hu with hu | rfl <;> rcases hv with hv | rfl
      · exact Or.inl ⟨hu,hv⟩
      · have he := unique_parent_connected T hT A hA _ u a hx hu ha huv.symm hax.symm
        exact Or.inr (Or.inl ⟨he,rfl⟩)
      · have he := unique_parent_connected T hT A hA _ v a hx hv ha huv hax.symm
        exact Or.inr (Or.inr (Or.inl ⟨he,rfl⟩))
      · exact False.elim (huv.ne rfl)}
  have hen : P.enlarged = insert x A := by
    change A ∪ univ.image w = insert x A
    rw [him]
    ext y
    simp
  exact ⟨P,hax,fun i => Fin.elim0 i,by rw [hen]; exact connected_insert_adj T A hA x a ha hax.symm⟩

/-- Append one new vertex to a tree path step. Uniqueness of the parent
is applied to the entire already grown induced subtree. -/
noncomputable def extend_step (T : SimpleGraph W) (hT : T.IsTree) (A : Finset W)
    {c : Nat} (P : TreeStep T A c) (x : W)
    (hx : x ∉ P.toPathStep.enlarged) (hadj : T.Adj (P.w (Fin.last c)) x) :
    TreeStep T A (c+1) := by
  classical
  let w : Fin (c+2) → W := Fin.snoc P.w x
  have hwcast : ∀ i : Fin (c+1), w i.castSucc = P.w i := by simp [w]
  have hwlast : w (Fin.last (c+1)) = x := by simp [w]
  have hwzero : w 0 = P.w 0 := by
    have h0 : (0 : Fin (c+2)) = (0 : Fin (c+1)).castSucc := by ext; rfl
    rw [h0,hwcast]
  have hpold : ∀ i, P.w i ∈ P.toPathStep.enlarged := fun i =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have him : (univ.image w : Finset W) = insert x (univ.image P.w) := by
    ext y
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · rintro ⟨i,rfl⟩
      refine Fin.lastCases (motive := fun i => w i = x ∨ ∃ j, P.w j = w i) ?_ (fun j => ?_) i
      · exact Or.inl hwlast
      · exact Or.inr ⟨j,(hwcast j).symm⟩
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨_,hwlast⟩
      · exact ⟨i.castSucc,hwcast i⟩
  have hset : A ∪ univ.image w = insert x P.toPathStep.enlarged := by
    rw [him]
    ext y
    simp only [PathStep.enlarged,Finset.mem_union,Finset.mem_insert]
    tauto
  have hwfresh : ∀ i, w i ∉ A := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hwlast]
      exact fun h => hx (Finset.mem_union_left _ h)
    · rw [hwcast]; exact P.fresh j
  have hwinj : Function.Injective w := by
    intro i
    refine Fin.lastCases (motive := fun i => ∀ j, w i = w j → i=j) ?_ (fun i' => ?_) i
    · intro j
      refine Fin.lastCases (motive := fun j => w (Fin.last (c+1)) = w j → Fin.last (c+1)=j) ?_ (fun j' => ?_) j
      · intro _; rfl
      · intro he
        rw [hwlast,hwcast] at he
        exact False.elim (hx (he ▸ hpold j'))
    · intro j
      refine Fin.lastCases (motive := fun j => w i'.castSucc = w j → i'.castSucc=j) ?_ (fun j' => ?_) j
      · intro he
        rw [hwcast,hwlast] at he
        exact False.elim (hx (he ▸ hpold i'))
      · intro he
        exact congrArg Fin.castSucc (P.inj (by simpa only [hwcast] using he))
  let P' : PathStep T A (c+1) :=
    {root := P.root,root_mem := P.root_mem,w := w,inj := hwinj,fresh := hwfresh,edges := by
      intro u hu v hv huv
      rw [hset,Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact False.elim (huv.ne rfl)
      · have he := unique_parent_connected T hT _ P.connected _ v (P.w (Fin.last c)) hx hv (hpold _) huv hadj.symm
        exact Or.inr (Or.inr (Or.inr ⟨Fin.last c,Or.inr ⟨by simpa only [hwcast] using he,
          by simpa using hwlast.symm⟩⟩))
      · have he := unique_parent_connected T hT _ P.connected _ u (P.w (Fin.last c)) hx hu (hpold _) huv.symm hadj.symm
        exact Or.inr (Or.inr (Or.inr ⟨Fin.last c,Or.inl ⟨by simpa only [hwcast] using he,
          by simpa using hwlast.symm⟩⟩))
      · rcases P.edges u hu v hv huv with h | h | h | ⟨i,h | h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h.1,by simpa only [hwzero] using h.2⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h.1,by simpa only [hwzero] using h.2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨i.castSucc,Or.inl ⟨by simpa only [hwcast] using h.1,
            by rw [show i.castSucc.succ=i.succ.castSucc by ext; simp,hwcast]; exact h.2⟩⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨i.castSucc,Or.inr ⟨by simpa only [hwcast] using h.1,
            by rw [show i.castSucc.succ=i.succ.castSucc by ext; simp,hwcast]; exact h.2⟩⟩))}
  refine ⟨P',?_,?_,?_⟩
  · change T.Adj P.root (w 0)
    rw [hwzero]
    exact P.first_adj
  · intro i
    change T.Adj (w i.castSucc) (w i.succ)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hwcast,show (Fin.last c).succ=Fin.last (c+1) by ext; simp,hwlast]
      exact hadj
    · rw [hwcast,show j.castSucc.succ=j.succ.castSucc by ext; simp,hwcast]
      exact P.next_adj j
  · change (T.induce ((A ∪ univ.image w : Finset W) : Set W)).Connected
    rw [hset]
    exact connected_insert_adj T _ P.connected x (P.w (Fin.last c)) (hpold _) hadj.symm

/-- If a grown path cannot leave the occupied subtree, its last vertex is
a leaf of the original tree, not just of the partial subtree. -/
theorem closed_step_leaf (T : SimpleGraph W) [DecidableRel T.Adj]
    (A : Finset W) {c : Nat} (P : TreeStep T A c)
    (hclosed : ∀ x ∉ P.toPathStep.enlarged, ¬ T.Adj (P.w (Fin.last c)) x) :
    T.degree (P.w (Fin.last c)) = 1 := by
  classical
  have hlast : P.w (Fin.last c) ∈ P.toPathStep.enlarged :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hlastA : P.w (Fin.last c) ∉ A := P.fresh _
  have hmem : ∀ y, T.Adj (P.w (Fin.last c)) y → y ∈ P.toPathStep.enlarged := by
    intro y hy
    by_contra hn
    exact hclosed y hn hy
  apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
  cases c with
  | zero =>
    have he : Fin.last 0 = (0 : Fin (0+1)) := by ext; rfl
    refine ⟨P.root,by simpa only [he] using P.first_adj.symm,?_⟩
    intro y hy
    rcases P.edges _ hlast y (hmem y hy) hy with h | h | h | ⟨i,_⟩
    · exact False.elim (hlastA h.1)
    · exact False.elim (hlastA (h.1.symm ▸ P.root_mem))
    · exact h.1
    · exact Fin.elim0 i
  | succ c =>
    let j : Fin (c+1) := Fin.last c
    have hj : j.succ = Fin.last (c+1) := by ext; simp [j]
    refine ⟨P.w j.castSucc,by rw [← hj]; exact (P.next_adj j).symm,?_⟩
    intro y hy
    rcases P.edges _ hlast y (hmem y hy) hy with h | h | h | ⟨i,h | h⟩
    · exact False.elim (hlastA h.1)
    · exact False.elim (hlastA (h.1.symm ▸ P.root_mem))
    · have hbad := congrArg Fin.val (P.inj h.2)
      simp at hbad
    · have hbad := congrArg Fin.val (P.inj h.1)
      simp at hbad
      omega
    · have he : (Fin.last (c+1)) = i.succ := P.inj h.2
      have hij : i = j := by
        apply Fin.ext
        have he' := congrArg Fin.val he
        simp [j] at he' ⊢
        omega
      simpa [hij] using h.1

/-- Complete a chunk, either reaching ell vertices or ending at a genuine leaf. -/
theorem fill_step (T : SimpleGraph W) (hT : T.IsTree) (A : Finset W)
    (ell : Nat) {c : Nat} (P : TreeStep T A c) (hc : c+1 ≤ ell) :
    ∃ j : Nat, ∃ Q : TreeStep T A j, j+1 ≤ ell ∧
      (j+1=ell ∨ (neighbors T (Q.w (Fin.last j))).card=1) := by
  classical
  have go : ∀ n : Nat, ∀ c : Nat, ∀ P : TreeStep T A c, c+1 ≤ ell →
      ell-(c+1)=n → ∃ j : Nat, ∃ Q : TreeStep T A j, j+1 ≤ ell ∧
        (j+1=ell ∨ (neighbors T (Q.w (Fin.last j))).card=1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro c P hc hn
      by_cases he : c+1=ell
      · exact ⟨c,P,hc,Or.inl he⟩
      by_cases hex : ∃ x ∉ P.toPathStep.enlarged, T.Adj (P.w (Fin.last c)) x
      · obtain ⟨x,hx,hax⟩ := hex
        exact ih (ell-(c+2)) (by omega) (c+1) (extend_step T hT A P x hx hax) (by omega) rfl
      · have hclosed : ∀ x ∉ P.toPathStep.enlarged, ¬ T.Adj (P.w (Fin.last c)) x :=
          fun x hx ha => hex ⟨x,hx,ha⟩
        have hleaf := closed_step_leaf T A P hclosed
        exact ⟨c,P,hc,Or.inr (by rw [neighbors_eq_neighborFinset,SimpleGraph.card_neighborFinset_eq_degree]; exact hleaf)⟩
  exact go _ c P hc rfl

noncomputable def omittedLeaves (T : SimpleGraph W) (A : Finset W) : Finset W :=
  (univ.filter (fun v => (neighbors T v).card=1)) \ A

/-- The decomposition is obtained by repeatedly taking paths of length ell
or stopping at a new leaf. Therefore there are at most as many short pieces
as original leaves, and every edge is accounted for. -/
theorem tree_path_plan (T : SimpleGraph W) (hT : T.IsTree)
    (ell : Nat) (hell : 0 < ell) (A : Finset W)
    (hA : (T.induce (A : Set W)).Connected) :
    ∃ b r : Nat, PathPlan T ell A b r ∧
      ell*b+r = Fintype.card W-A.card ∧
      r ≤ (ell-1)*(omittedLeaves T A).card := by
  classical
  have go : ∀ n : Nat, ∀ A : Finset W,
      (T.induce (A : Set W)).Connected → Fintype.card W-A.card=n →
      ∃ b r : Nat, PathPlan T ell A b r ∧
        ell*b+r = Fintype.card W-A.card ∧
        r ≤ (ell-1)*(omittedLeaves T A).card := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hA hn
      by_cases hfull : A=univ
      · subst A
        exact ⟨0,0,PathPlan.done,by simp,by simp⟩
      have hAnonempty : A.Nonempty := by
        obtain ⟨v⟩ := hA.nonempty
        exact ⟨v.val,v.property⟩
      obtain ⟨a,ha,x,hx,hax⟩ := outgoing_edge T hT A hAnonempty hfull
      obtain ⟨c,P,hc,hend⟩ := fill_step T hT A ell (start_step T hT A hA a x ha hx hax) (by omega)
      let A' := P.toPathStep.enlarged
      have hsub : A ⊆ A' := Finset.subset_union_left
      have hdis : Disjoint A (univ.image P.w) := by
        apply Finset.disjoint_left.mpr
        intro y hy hz
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
        exact P.fresh i hy
      have hcard : A'.card = A.card+c+1 := by
        change (A ∪ univ.image P.w).card = _
        rw [Finset.card_union_of_disjoint hdis,Finset.card_image_of_injective _ P.inj,Finset.card_univ,Fintype.card_fin]
        omega
      have hcardle : A'.card ≤ Fintype.card W := Finset.card_le_univ _
      obtain ⟨b,r,hplan,hcount,hreserve⟩ := ih _ (by omega) A' P.connected rfl
      have hleafsub : omittedLeaves T A' ⊆ omittedLeaves T A := by
        intro v hv
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hv).1,fun h => (Finset.mem_sdiff.mp hv).2 (hsub h)⟩
      rcases hend with he | he
      · refine ⟨b+1,r,PathPlan.full P.toPathStep he hplan,?_,?_⟩
        · rw [Nat.mul_add,Nat.mul_one]
          omega
        · exact hreserve.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hleafsub))
      · by_cases heq : c+1=ell
        · refine ⟨b+1,r,PathPlan.full P.toPathStep heq hplan,?_,?_⟩
          · rw [Nat.mul_add,Nat.mul_one]; omega
          · exact hreserve.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hleafsub))
        · have hshort : c+1<ell := by omega
          let y := P.w (Fin.last c)
          have hyA : y ∉ A := P.fresh _
          have hy' : y ∈ A' := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hyold : y ∈ omittedLeaves T A := by
            apply Finset.mem_sdiff.mpr
            exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,hyA⟩
          have hynew : y ∉ omittedLeaves T A' := fun h => (Finset.mem_sdiff.mp h).2 hy'
          have hlt : (omittedLeaves T A').card < (omittedLeaves T A).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hleafsub,fun h => hynew (h.symm ▸ hyold)⟩)
          have hmul := Nat.mul_le_mul_left (ell-1) (show (omittedLeaves T A').card+1 ≤ (omittedLeaves T A).card by omega)
          refine ⟨b,r+c+1,PathPlan.short P.toPathStep hshort hplan,by omega,?_⟩
          rw [Nat.mul_add,Nat.mul_one] at hmul
          omega
  exact go _ A hA rfl


end
#print axioms unique_parent_connected
#print axioms extend_step
#print axioms tree_path_plan
end Erdos580
