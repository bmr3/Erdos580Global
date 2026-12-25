import Erdos580.StrictTwoThirds

namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

/-- A graph-specific exact bound on the loss of cut-degree when deleting a set. -/
theorem cutDegree_sdiff_lower {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (L U : Finset V) (hU : U ⊆ L) (v : V) :
    cutDegree G L v ≤ cutDegree G (L \ U) v + U.card := by
  classical
  have h : (neighbors G v ∩ L) \ (neighbors G v ∩ U) = neighbors G v ∩ (L \ U) := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hs : neighbors G v ∩ U ⊆ neighbors G v ∩ L := by
    intro x hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,hU (Finset.mem_inter.mp hx).2⟩
  have hc := Finset.card_sdiff_add_card_inter (neighbors G v ∩ L) (neighbors G v ∩ U)
  have he : (neighbors G v ∩ L) ∩ (neighbors G v ∩ U) = neighbors G v ∩ U :=
    Finset.inter_eq_right.mpr hs
  rw [h,he] at hc
  have hu := Finset.card_le_card (Finset.inter_subset_right (s₁ := neighbors G v) (s₂ := U))
  unfold cutDegree
  omega

/-- The precise range considered in the strict two-thirds argument:
    1500000 m ≤ 1000001 k. In a counterexample the forbidden tree has
    very few leaves, and deleting at most k/10000 high vertices yields
    a host of minimum degree at least .31 N and density at least .332 N².
    No probabilistic or cycle theorem is assumed. -/
theorem strict_counterexample_core (k m : Nat) (hk : 0 < k) (hm : 3 ≤ m)
    (hmk : m ≤ k) (hsize : 1500000*m ≤ 1000001*k)
    (G : SimpleGraph (Fin (2*k))) (T : SimpleGraph (Fin m)) (hT : T.IsTree)
    (L : Finset (Fin (2*k))) (hL : L.card = k)
    (hdeg : ∀ v ∈ L, (neighbors G v).card = k)
    (hind : ∀ x ∈ Lᶜ, ∀ y ∈ Lᶜ, ¬ G.Adj x y)
    (hfree : ¬ Contains G T) :
    let A := internalSet T
    500000 * (m - A.card + 6) ≤ k ∧ 4000000 ≤ k ∧
    ∃ J ⊆ L, 9999*k ≤ 10000*J.card ∧
      (∀ v ∈ J, 31*J.card ≤ 100*cutDegree G J v) ∧
      332*J.card*J.card ≤ 1000*edgeCount (G.induce (J : Set (Fin (2*k)))) := by
  classical
  let A := internalSet T
  let e := edgeCount (G.induce (L : Set (Fin (2*k))))
  obtain ⟨hAf,hlo,hup,hnecessary⟩ := normalized_core_bounds k m hk hm hmk G T hT L hL hdeg hind hfree
  change 2 ≤ A.card at hAf
  change k*k ≤ e+k*(m-2) at hlo
  change 2*e ≤ (A.card-2)*k at hup
  change 2*k+(m-A.card)+6 ≤ 3*m at hnecessary
  have hm' : 3 ≤ Fintype.card (Fin m) := by simpa
  obtain ⟨hcore,hF,_,hAle⟩ := internalSet_leafCore T hT hm'
  change A.card + 2 ≤ Fintype.card (Fin m) at hAle
  simp only [Fintype.card_fin] at hAle
  have hr : 500000*(m-A.card+6) ≤ k := by omega
  have hkbig : 4000000 ≤ k := by omega
  refine ⟨hr,hkbig,?_⟩
  have hm2 : m-2+2=m := by omega
  have hA2 : A.card-2+2=A.card := by omega
  have hmi : (m-2 : Nat) * k + 2*k = m*k := by rw [← Nat.add_mul,hm2]
  have hAi : (A.card-2 : Nat)*k+2*k=A.card*k := by rw [← Nat.add_mul,hA2]
  have helo : 1000000*e ≥ 333332*k*k := by
    have hsizek := Nat.mul_le_mul_right k hsize
    nlinarith only [hlo,hmi,hsizek]
  have hq : 66*k ≤ 100*(A.card-2) := by
    have hmul : (66*k)*k ≤ (100*(A.card-2))*k := by
      nlinarith only [helo,hup]
    exact Nat.le_of_mul_le_mul_right hmul hk
  have hdef : 500000*((A.card-2 : Nat)*k) ≤ 1000000*e + k*k := by
    have hsizek := Nat.mul_le_mul_right k hsize
    have hfs : A.card ≤ m := by omega
    have hfs' := Nat.mul_le_mul_right k hfs
    nlinarith only [hlo,hmi,hAi,hsizek,hfs']
  let U := L.filter (fun v => 25*cutDegree G L v < 8*k)
  let J := L \ U
  have hU : U ⊆ L := Finset.filter_subset _ _
  have hJ : J ⊆ L := Finset.sdiff_subset
  have hcard : J.card + U.card = k := by
    dsimp [J]
    rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hU,hL]
    have := Finset.card_le_card hU
    omega
  have hdegree : ∀ v ∈ L, Fintype.card (Fin m) ≤ (neighbors G v).card := by
    intro v hv
    simpa [hdeg v hv] using hmk
  have hp := core_peel_deficit G T A hcore hF hAf L U hU hdegree hfree
  change (∑ v ∈ U, ((A.card : Int)-2-2*(cutDegree G L v : Int))) +
    2*(edgeCount (G.induce (U : Set (Fin (2*k)))) : Int) ≤
    ((A.card : Int)-2)*(L.card : Int)-2*(e : Int) at hp
  rw [hL] at hp
  have hsum : (∑ v ∈ U, (k : Int)) ≤
      ∑ v ∈ U, 50*((A.card : Int)-2-2*(cutDegree G L v : Int)) := by
    apply Finset.sum_le_sum
    intro v hv
    have hv' := (Finset.mem_filter.mp hv).2
    have hq' : (66 : Int)*k ≤ 100*((A.card : Int)-2) := by exact_mod_cast hq
    have hv'' : (25 : Int)*cutDegree G L v < 8*k := by exact_mod_cast hv'
    linarith
  rw [← Finset.mul_sum] at hsum
  simp only [Finset.sum_const,nsmul_eq_mul] at hsum
  have hdef' : (500000 : Int)*(((A.card : Int)-2)*(k : Int)) ≤
      1000000*(e : Int)+(k : Int)*(k : Int) := by exact_mod_cast hdef
  have hUbound' : (10000 : Int)*(U.card : Int)*(k : Int) ≤ (k : Int)*(k : Int) := by
    have hnonneg : 0 ≤ (edgeCount (G.induce (U : Set (Fin (2*k)))) : Int) := by positivity
    nlinarith only [hsum,hp,hdef',hnonneg]
  have hUboundN : 10000*U.card*k ≤ k*k := by exact_mod_cast hUbound'
  have hUbound : 10000*U.card ≤ k := Nat.le_of_mul_le_mul_right hUboundN hk
  refine ⟨J,hJ,by omega,?_,?_⟩
  · intro v hv
    have hvL := hJ hv
    have hvU : v ∉ U := (Finset.mem_sdiff.mp hv).2
    have hCut : 8*k ≤ 25*cutDegree G L v := by
      by_contra hn
      apply hvU
      exact Finset.mem_filter.mpr ⟨hvL,by omega⟩
    have hloss := cutDegree_sdiff_lower G L U hU v
    change cutDegree G L v ≤ cutDegree G J v + U.card at hloss
    omega
  · have hdel := induced_edge_deletion_identity G L U hU
    change 2*edgeCount (G.induce (J : Set (Fin (2*k)))) +
      2*(∑ v ∈ U, cutDegree G L v) =
      2*e+2*edgeCount (G.induce (U : Set (Fin (2*k)))) at hdel
    have hs : (∑ v ∈ U, cutDegree G L v) ≤ U.card*k := by
      calc
        _ ≤ ∑ _v ∈ U, k := Finset.sum_le_sum (fun v _ => by
          unfold cutDegree
          exact (Finset.card_le_card Finset.inter_subset_right).trans (Nat.le_of_eq hL))
        _ = _ := by simp
    have hkU := Nat.mul_le_mul_right k hUbound
    have hjcard : J.card ≤ k := by omega
    have hjk := Nat.mul_le_mul_right J.card hjcard
    have hjk' := Nat.mul_le_mul_left k hjcard
    nlinarith only [hdel,hs,helo,hkU,hjk,hjk']

#print axioms cutDegree_sdiff_lower
#print axioms strict_counterexample_core
end Erdos580
