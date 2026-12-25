import Erdos580.BlockAssembly

namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

section
variable {V W I : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I]

noncomputable def accessibleSet (G : SimpleGraph V) (v : V) (B : I → Finset V) (ell : Nat) : Finset I := by
  classical
  exact univ.filter (fun i : I => ∃ c : Nat, c+1=ell ∧ Nonempty (FreshPath G v (B i) c))

/-- All access requirements, separated from the still external construction
of a good partition. A block is available from v if it supplies a fresh
path of ell vertices beginning at a neighbor of v. -/
structure BlockHost (G : SimpleGraph V) (ell : Nat) (J R : Finset V)
    (B : I → Finset V) (a d : Nat) : Prop where
  reserve_sub : R ⊆ J
  block_sub : ∀ i, B i ⊆ J
  separated : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  reserve_disjoint : ∀ i, Disjoint R (B i)
  reserve_deg : ∀ v ∈ J, d ≤ cutDegree G R v
  access : ∀ v ∈ J, a ≤ (accessibleSet G v B ell).card

/-- Resource accounting for actual partial embeddings (not just counts). -/
structure BlockState (G : SimpleGraph V) (T : SimpleGraph W) (A : Finset W)
    (f : W → V) (J R : Finset V) (B : I → Finset V) (C : Finset I) : Prop where
  copy : PartialCopy G T A f
  in_host : A.image f ⊆ J
  unused_free : ∀ i ∉ C, Disjoint (B i) (A.image f)

/-- Resource induction: simultaneously allocate disjoint long blocks and
all the short paths in the reserve. -/
theorem allocate_plan (G : SimpleGraph V) (T : SimpleGraph W)
    (ell : Nat) (J R : Finset V) (B : I → Finset V) (a d : Nat)
    (host : BlockHost G ell J R B a d)
    {A : Finset W} {b r : Nat} (plan : PathPlan T ell A b r)
    (f : W → V) (C : Finset I) (state : BlockState G T A f J R B C)
    (hb : C.card+b ≤ a) (hr : (A.image f ∩ R).card+r ≤ d) : Contains G T := by
  classical
  induction plan generalizing f C with
  | done =>
    exact ⟨f,fun u v h => state.copy.inj (Finset.mem_univ u) (Finset.mem_univ v) h,
      fun _ _ h => state.copy.edges _ (Finset.mem_univ _) _ (Finset.mem_univ _) h⟩
  | @full A c b r P hc rest ih =>
    have hv : f P.root ∈ J := state.in_host (Finset.mem_image.mpr ⟨_,P.root_mem,rfl⟩)
    let Good : Finset I := accessibleSet G (f P.root) B ell
    have hGood : a ≤ Good.card := host.access _ hv
    obtain ⟨i,hi,hic⟩ := free_neighbor Good C (by omega)
    have hi' : i ∈ accessibleSet G (f P.root) B ell := hi
    unfold accessibleSet at hi'
    obtain ⟨c',heq,⟨Q⟩⟩ := (Finset.mem_filter.mp hi').2
    have hcc : c'=c := by omega
    subst c'
    obtain ⟨g,hcopy,hkeep,him⟩ := extend_path_copy G T A f state.copy P (B i) Q (state.unused_free i hic)
    have hnewmem : univ.image Q.f ⊆ B i := by
      intro z hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      exact Q.mem j
    have hstate : BlockState G T P.enlarged g J R B (insert i C) := by
      refine ⟨hcopy,?_,?_⟩
      · rw [him]
        exact Finset.union_subset state.in_host (hnewmem.trans (host.block_sub i))
      · intro j hj
        have hjC : j ∉ C := fun h => hj (Finset.mem_insert_of_mem h)
        have hji : j ≠ i := fun h => hj (h.symm ▸ Finset.mem_insert_self i C)
        rw [him,Finset.disjoint_union_right]
        exact ⟨state.unused_free j hjC,(host.separated j i hji).mono_right hnewmem⟩
    have hRinter : (univ.image Q.f ∩ R : Finset V) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp ((host.reserve_disjoint i).symm.mono_left hnewmem)
    have hreserve : (P.enlarged.image g ∩ R).card = (A.image f ∩ R).card := by
      rw [him,Finset.union_inter_distrib_right,hRinter,Finset.union_empty]
    apply ih g (insert i C) hstate
    · rw [Finset.card_insert_of_notMem hic]
      omega
    · omega
  | @short A c b r P hc rest ih =>
    have hv : f P.root ∈ J := state.in_host (Finset.mem_image.mpr ⟨_,P.root_mem,rfl⟩)
    obtain ⟨Q⟩ := reserve_path G J R (A.image f) host.reserve_sub d host.reserve_deg
      (f P.root) hv c (by omega)
    have hd : Disjoint (R \ A.image f) (A.image f) :=
      Finset.disjoint_left.mpr (fun z hz hzu => (Finset.mem_sdiff.mp hz).2 hzu)
    obtain ⟨g,hcopy,hkeep,him⟩ := extend_path_copy G T A f state.copy P _ Q hd
    have hnewmem : univ.image Q.f ⊆ R := by
      intro z hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_sdiff.mp (Q.mem j)).1
    have hstate : BlockState G T P.enlarged g J R B C := by
      refine ⟨hcopy,?_,?_⟩
      · rw [him]
        exact Finset.union_subset state.in_host (hnewmem.trans host.reserve_sub)
      · intro j hj
        rw [him,Finset.disjoint_union_right]
        exact ⟨state.unused_free j hj,(host.reserve_disjoint j).symm.mono_right hnewmem⟩
    have hnewcard : (univ.image Q.f).card = c+1 := by simp [Finset.card_image_of_injective _ Q.inj]
    have hreserve : (P.enlarged.image g ∩ R).card ≤ (A.image f ∩ R).card+c+1 := by
      rw [him,Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr hnewmem]
      have h := Finset.card_union_le (A.image f ∩ R) (univ.image Q.f)
      omega
    exact ih g C hstate hb (by omega)

/-- A single root in the reserve initializes an actual embedding. -/
theorem contains_of_block_plan (G : SimpleGraph V) (T : SimpleGraph W)
    (ell : Nat) (J R : Finset V) (B : I → Finset V) (a d : Nat)
    (host : BlockHost G ell J R B a d)
    (w : W) (v : V) (hv : v ∈ R) {b r : Nat}
    (plan : PathPlan T ell {w} b r) (hb : b ≤ a) (hr : 1+r ≤ d) :
    Contains G T := by
  classical
  let f : W → V := fun _ => v
  have him : ({w} : Finset W).image f = {v} := by simp [f]
  have hstate : BlockState G T {w} f J R B ∅ := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro x hx y hy _
      simp only [Finset.coe_singleton,Set.mem_singleton_iff] at hx hy
      exact hx.trans hy.symm
    · intro x hx y hy h
      simp only [Finset.mem_singleton] at hx hy
      subst x; subst y
      exact False.elim (h.ne rfl)
    · rw [him]
      exact Finset.singleton_subset_iff.mpr (host.reserve_sub hv)
    · intro i _
      rw [him]
      exact (host.reserve_disjoint i).symm.mono_right (Finset.singleton_subset_iff.mpr hv)
  apply allocate_plan G T ell J R B a d host plan f ∅ hstate
  · simpa using hb
  · rw [him,Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hv),Finset.card_singleton]
    exact hr

end
#print axioms allocate_plan
#print axioms contains_of_block_plan
end Erdos580
