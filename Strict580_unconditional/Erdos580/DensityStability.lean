import Erdos580.EdgeCounts
import Erdos580.Extremal548
import Erdos580.CoreExtension

namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

section GraphCounts
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cutDegree_union_of_disjoint (G : SimpleGraph V) (L U : Finset V)
    (hd : Disjoint L U) (x : V) :
    cutDegree G (L ∪ U) x = cutDegree G L x + cutDegree G U x := by
  classical
  simp only [cutDegree_eq_sum]
  exact Finset.sum_union hd

/-- The only edges added to L on taking a subset U of an independent
    complement are the edges from the new vertices to L. -/
theorem induced_union_independent_edge_count (G : SimpleGraph V) (L U : Finset V)
    (hU : U ⊆ Lᶜ) (hind : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ G.Adj x y) :
    2*edgeCount (G.induce ((L ∪ U : Finset V) : Set V)) =
      2*edgeCount (G.induce (L : Set V)) +
        2*(∑ x ∈ U, (neighbors G x).card) := by
  classical
  have hd : Disjoint L U := Finset.disjoint_left.mpr (fun x hx hxu => (Finset.mem_compl.mp (hU hxu)) hx)
  have hz : ∀ x ∈ U, cutDegree G U x = 0 := by
    intro x hx
    exact cutDegree_zero_of_independent G U (fun y hy z hz => hind y (hU hy) z (hU hz)) x hx
  have htot : ∀ x ∈ U, (neighbors G x).card = cutDegree G L x := by
    intro x hx
    rw [degree_split G L x, cutDegree_zero_of_independent G Lᶜ hind x (hU hx), Nat.add_zero]
  have hzero : ∑ x ∈ U, cutDegree G U x = 0 := Finset.sum_eq_zero hz
  have hs : (∑ x ∈ U, (neighbors G x).card) = ∑ x ∈ U, cutDegree G L x := Finset.sum_congr rfl htot
  have htot' := internal_degree_sum G (L ∪ U)
  have hL' := internal_degree_sum G L
  have hc := cutSum_symm G L U
  simp_rw [cutDegree_union_of_disjoint G L U hd] at htot'
  rw [Finset.sum_union hd, Finset.sum_add_distrib, Finset.sum_add_distrib] at htot'
  omega

/-- All induced subgraphs of a T-free graph are T-free. -/
theorem induced_not_contains_of_not_contains {W : Type*} (G : SimpleGraph V) (T : SimpleGraph W)
    (A : Finset V) (hfree : ¬ Contains G T) :
    ¬ Contains (G.induce (A : Set V)) T := by
  rintro ⟨f,hf,ha⟩
  apply hfree
  refine ⟨fun x => (f x).val, fun _ _ heq => hf (Subtype.ext heq), ?_⟩
  intro u v h
  exact ha h

theorem density_edgeCount_eq_ncard (G : SimpleGraph V) : edgeCount G = G.edgeSet.ncard := by
  classical
  unfold edgeCount
  exact (Set.ncard_eq_toFinset_card' _).symm

end GraphCounts

section Arithmetic
variable {V : Type*} [DecidableEq V]

/-- A signed degree sum is bounded by the excess of edges in the full core. -/
theorem signed_degree_sum (U : Finset V) (d : V → Nat) (t : Int) :
    (∑ x ∈ U, (2 * (d x : Int) - t)) =
      2 * ((∑ x ∈ U, d x : Nat) : Int) - t * (U.card : Int) := by
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp [Nat.cast_sum, mul_comm]

/-- Finite L1 control from all subset upper bounds. The identity is exact. -/
theorem signed_l1_bound (S : Finset V) (x : V → Int) (P Q : Int)
    (hsub : ∀ U ⊆ S, (∑ s ∈ U, x s) ≤ P)
    (hs : (∑ s ∈ S, x s) = Q) :
    (∑ s ∈ S, |x s|) ≤ 2*P-Q := by
  classical
  let U := S.filter (fun s => 0 ≤ x s)
  have hu : U ⊆ S := Finset.filter_subset _ _
  have hs' : (∑ s ∈ S, |x s|) = 2*(∑ s ∈ U, x s) - ∑ s ∈ S, x s := by
    have he : (∑ s ∈ S, |x s|) = ∑ s ∈ S, (2*(if 0 ≤ x s then x s else 0) - x s) := by
      apply Finset.sum_congr rfl
      intro s hs
      by_cases h : 0 ≤ x s
      · rw [abs_of_nonneg h, if_pos h]; ring
      · rw [abs_of_nonpos (by omega), if_neg h]; ring
    rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  rw [hs', hs]
  linarith [hsub U hu]

end Arithmetic

section Stability

/-- Quantitative low-side degree stability in a normalized median-degree host.
    It uses the full sharp Erdős–Sós theorem for every induced subgraph.
    There is no finite-order assumption and no hypothesis on the leaf count. -/
theorem normalized_low_degree_stability (k m : Nat) (hk : 0 < k) (hm : 2 ≤ m)
    (G : SimpleGraph (Fin (2*k))) (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (L : Finset (Fin (2*k))) (hL : L.card = k)
    (hdeg : ∀ v ∈ L, (neighbors G v).card = k)
    (hind : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ G.Adj x y)
    (hfree : ¬ Contains G T) :
    (∑ s ∈ Lᶜ, |2 * ((neighbors G s).card : Int) - ((m : Int) - 2)|) ≤
      (k : Int) * (3 * (m : Int) - 2 * (k : Int) - 6) := by
  classical
  let e := edgeCount (G.induce (L : Set (Fin (2*k))))
  let t : Int := (m : Int) - 2
  let d : Fin (2*k) → Nat := fun s => (neighbors G s).card
  let x : Fin (2*k) → Int := fun s => 2 * (d s : Int) - t
  have hS : Lᶜ.card = k := by simp [Finset.card_compl, hL]; omega
  have hsub : ∀ U ⊆ Lᶜ, (∑ s ∈ U, x s) ≤ t*(k : Int)-2*(e : Int) := by
    intro U hU
    have hd : Disjoint L U := Finset.disjoint_left.mpr (fun v hv hvU => (Finset.mem_compl.mp (hU hvU)) hv)
    have hcard : (L ∪ U).card = k + U.card := by rw [Finset.card_union_of_disjoint hd, hL]
    have hpos : 0 < Fintype.card ((L ∪ U : Finset (Fin (2*k))) : Set (Fin (2*k))) := by simp [hcard]; omega
    have he := induced_union_independent_edge_count G L U hU hind
    have hb := tree_free_edge_bound T hT (by simpa using hm) (G.induce ((L ∪ U : Finset (Fin (2*k))) : Set (Fin (2*k)))) hpos
      (induced_not_contains_of_not_contains G T (L ∪ U) hfree)
    rw [← density_edgeCount_eq_ncard] at hb
    simp only [Fintype.card_fin] at hb
    have hcardType : Fintype.card ((L ∪ U : Finset (Fin (2*k))) : Set (Fin (2*k))) = k + U.card := by simp [hcard]
    rw [hcardType] at hb
    rw [he] at hb
    change 2 * e + 2 * (∑ s ∈ U, d s) ≤ (m-2)*(k+U.card) at hb
    change (∑ s ∈ U, (2*(d s : Int)-t)) ≤ _
    rw [signed_degree_sum]
    have hb' : 2*(e : Int)+2*((∑ s ∈ U, d s : Nat) : Int) ≤ ((m : Int)-2)*((k : Int)+(U.card : Int)) := by
      exact_mod_cast hb
    dsimp [t]
    nlinarith only [hb']
  have hcross := (normalized_edge_counts G L k hL hdeg hind).1
  have hds : (∑ s ∈ Lᶜ, d s) = (∑ s ∈ Lᶜ, cutDegree G L s) := by
    apply Finset.sum_congr rfl
    intro s hs
    change (neighbors G s).card = cutDegree G L s
    rw [degree_split G L s, cutDegree_zero_of_independent G Lᶜ hind s hs, Nat.add_zero]
  rw [cutSum_symm G L Lᶜ, ← hds] at hcross
  change 2*e+(∑ s ∈ Lᶜ, d s) = k*k at hcross
  have hcross' : 2*(e : Int)+((∑ s ∈ Lᶜ, d s : Nat) : Int) = (k : Int)*(k : Int) := by exact_mod_cast hcross
  have hsum : (∑ s ∈ Lᶜ, x s) = 2*(k : Int)*(k : Int)-4*(e : Int)-t*(k : Int) := by
    change (∑ s ∈ Lᶜ, (2*(d s : Int)-t)) = _
    rw [signed_degree_sum, hS]
    linarith only [hcross']
  have hb := signed_l1_bound Lᶜ x (t*(k : Int)-2*(e : Int)) _ hsub hsum
  change (∑ s ∈ Lᶜ, |x s|) ≤ _
  dsimp [t] at hb
  nlinarith only [hb]

end Stability

#print axioms induced_union_independent_edge_count
#print axioms signed_l1_bound
#print axioms normalized_low_degree_stability
end Erdos580
