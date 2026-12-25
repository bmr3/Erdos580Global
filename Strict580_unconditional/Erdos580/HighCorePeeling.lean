import Erdos580.DensityStability

namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

section
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Exact induced-edge deletion identity, with internal deleted edges counted once. -/
theorem induced_edge_deletion_identity (G : SimpleGraph V) (L U : Finset V)
    (hU : U ⊆ L) :
    2 * edgeCount (G.induce ((L \ U : Finset V) : Set V)) +
      2 * (∑ x ∈ U, cutDegree G L x) =
      2 * edgeCount (G.induce (L : Set V)) +
      2 * edgeCount (G.induce (U : Set V)) := by
  classical
  let B := L \ U
  have hd : Disjoint U B := by
    apply Finset.disjoint_left.mpr
    intro x hx hxB
    exact (Finset.mem_sdiff.mp hxB).2 hx
  have hu : U ∪ B = L := by
    ext x
    simp only [B, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hx | hx)
      · exact hU hx
      · exact hx.1
    · intro hx
      by_cases h : x ∈ U
      · exact Or.inl h
      · exact Or.inr ⟨hx,h⟩
  have htot := internal_degree_sum G (U ∪ B)
  simp_rw [cutDegree_union_of_disjoint G U B hd] at htot
  rw [Finset.sum_union hd, Finset.sum_add_distrib, Finset.sum_add_distrib, hu] at htot
  have h1 := internal_degree_sum G U
  have h2 := internal_degree_sum G B
  have h3 := cutSum_symm G U B
  have hsum : (∑ x ∈ U, cutDegree G L x) =
      (∑ x ∈ U, cutDegree G U x) + ∑ x ∈ U, cutDegree G B x := by
    rw [← hu]
    simp_rw [cutDegree_union_of_disjoint G U B hd]
    rw [Finset.sum_add_distrib]
  change 2 * edgeCount (G.induce (B : Set V)) + _ = _
  omega

/-- Every deleted set obeys a uniform deficit bound in a forbidden leaf core.
    This is the exact (doubled, integral) peeling inequality used in the block argument. -/
theorem core_peel_deficit {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (T : SimpleGraph W)
    (A : Finset W) (hcore : LeafCore T A) (hF : (T.induce (A : Set W)).IsTree)
    (hf : 2 ≤ A.card) (L U : Finset V) (hU : U ⊆ L)
    (hdeg : ∀ v ∈ L, Fintype.card W ≤ (neighbors G v).card)
    (hfree : ¬ Contains G T) :
    (∑ v ∈ U, ((A.card : Int) - 2 - 2 * (cutDegree G L v : Int))) +
      2 * (edgeCount (G.induce (U : Set V)) : Int) ≤
      ((A.card : Int) - 2) * (L.card : Int) -
      2 * (edgeCount (G.induce (L : Set V)) : Int) := by
  classical
  let B := L \ U
  have hB : B ⊆ L := Finset.sdiff_subset
  have hBN : B.card + U.card = L.card := by
    dsimp [B]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU]
    have := Finset.card_le_card hU
    omega
  have hbound : 2 * edgeCount (G.induce (B : Set V)) ≤ (A.card - 2) * B.card := by
    by_cases hb : B.card = 0
    · have he : B = ∅ := Finset.card_eq_zero.mp hb
      have h := internal_degree_sum G B
      rw [he, Finset.sum_empty] at h
      rw [he]
      omega
    · have hpos : 0 < Fintype.card (B : Set V) := by simpa using (Nat.pos_of_ne_zero hb)
      have hA : Fintype.card (A : Set W) = A.card := by simp
      have hcardB : Fintype.card (B : Set V) = B.card := by simp
      have h := tree_free_edge_bound (T.induce (A : Set W)) hF (by rw [hA]; exact hf)
        (G.induce (B : Set V)) hpos
        (induced_core_free G T A B hcore (fun v hv => hdeg v (hB hv)) hfree)
      rw [← density_edgeCount_eq_ncard, hA, hcardB] at h
      exact h
  have hi := induced_edge_deletion_identity G L U hU
  change 2 * edgeCount (G.induce (B : Set V)) + _ = _ at hi
  have hi' : 2 * (edgeCount (G.induce (B : Set V)) : Int) +
      2 * ((∑ x ∈ U, cutDegree G L x : Nat) : Int) =
      2 * (edgeCount (G.induce (L : Set V)) : Int) +
      2 * (edgeCount (G.induce (U : Set V)) : Int) := by exact_mod_cast hi
  have hb' : 2 * (edgeCount (G.induce (B : Set V)) : Int) ≤
      ((A.card : Int) - 2) * (B.card : Int) := by exact_mod_cast hbound
  have hc : (B.card : Int) + (U.card : Int) = (L.card : Int) := by exact_mod_cast hBN
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [Nat.cast_sum] at hi'
  nlinarith only [hi',hb',hc,congrArg (fun x : Int => ((A.card : Int) - 2) * x) hc]

end
#print axioms induced_edge_deletion_identity
#print axioms core_peel_deficit
end Erdos580
