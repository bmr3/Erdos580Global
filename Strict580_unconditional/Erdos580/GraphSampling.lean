import Erdos580.SamplingMean

namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cutDegree_insert (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (x v : V) (hx : x ∉ A) :
    cutDegree G (insert x A) v = cutDegree G A v + (if G.Adj v x then 1 else 0) := by
  classical
  simp [cutDegree_eq_sum, Finset.sum_insert hx, Nat.add_comm]

theorem cutDegree_le_card (G : SimpleGraph V) (A : Finset V) (v : V) :
    cutDegree G A v ≤ A.card := by
  exact Finset.card_le_card Finset.inter_subset_right

theorem cutDegree_lip (G : SimpleGraph V) (S : Finset V) (v : V) (a : Nat) :
    LipOn S (fun A => (cutDegree G A v:ℝ)) a 1 := by
  classical
  intro A hA hcard x hx y hy
  have hb : ∀ z, cutDegree G A v ≤ cutDegree G (insert z A) v ∧
      cutDegree G (insert z A) v ≤ cutDegree G A v+1 := by
    intro z
    by_cases hz : z ∈ A
    · simp [Finset.insert_eq_of_mem hz]
    · rw [cutDegree_insert G A z v hz]
      split_ifs <;> omega
  have hx' := hb x
  have hy' := hb y
  have hx1 : (cutDegree G A v:ℝ) ≤ cutDegree G (insert x A) v := by exact_mod_cast hx'.1
  have hx2 : (cutDegree G (insert x A) v:ℝ) ≤ (cutDegree G A v:ℝ)+1 := by exact_mod_cast hx'.2
  have hy1 : (cutDegree G A v:ℝ) ≤ cutDegree G (insert y A) v := by exact_mod_cast hy'.1
  have hy2 : (cutDegree G (insert y A) v:ℝ) ≤ (cutDegree G A v:ℝ)+1 := by exact_mod_cast hy'.2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem edgeCount_insert (G : SimpleGraph V) (A : Finset V) (x : V) (hx : x ∉ A) :
    edgeCount (G.induce (↑(insert x A) : Set V)) =
      edgeCount (G.induce (↑A : Set V)) + cutDegree G A x := by
  classical
  have h1 := internal_degree_sum G (insert x A)
  have h2 := internal_degree_sum G A
  rw [Finset.sum_insert hx] at h1
  have hxx : cutDegree G (insert x A) x = cutDegree G A x := by
    simp [cutDegree_insert G A x x hx]
  have hsum : (∑ v ∈ A, cutDegree G (insert x A) v) =
      (∑ v ∈ A, cutDegree G A v)+cutDegree G A x := by
    simp_rw [cutDegree_insert G A x _ hx,Finset.sum_add_distrib,cutDegree_eq_sum G A x]
    congr 1
    apply Finset.sum_congr rfl
    intro v hv
    rw [G.adj_comm]
  rw [hxx,hsum] at h1
  omega

theorem edgeCount_lip (G : SimpleGraph V) (S : Finset V) (a : Nat) :
    LipOn S (fun A => (edgeCount (G.induce (A : Set V)):ℝ)) a a := by
  classical
  intro A hA hcard x hx y hy
  have hb : ∀ z, edgeCount (G.induce (A : Set V)) ≤ edgeCount (G.induce (↑(insert z A) : Set V)) ∧
      edgeCount (G.induce (↑(insert z A) : Set V)) ≤ edgeCount (G.induce (A : Set V))+a := by
    intro z
    by_cases hz : z ∈ A
    · rw [Finset.insert_eq_of_mem hz]
      omega
    · rw [edgeCount_insert G A z hz]
      have h := cutDegree_le_card G A z
      omega
  have hx' := hb x
  have hy' := hb y
  have hx1 : (edgeCount (G.induce (A : Set V)):ℝ) ≤ edgeCount (G.induce (↑(insert x A) : Set V)) := by exact_mod_cast hx'.1
  have hx2 : (edgeCount (G.induce (↑(insert x A) : Set V)):ℝ) ≤ (edgeCount (G.induce (A : Set V)):ℝ)+a := by exact_mod_cast hx'.2
  have hy1 : (edgeCount (G.induce (A : Set V)):ℝ) ≤ edgeCount (G.induce (↑(insert y A) : Set V)) := by exact_mod_cast hy'.1
  have hy2 : (edgeCount (G.induce (↑(insert y A) : Set V)):ℝ) ≤ (edgeCount (G.induce (A : Set V)):ℝ)+a := by exact_mod_cast hy'.2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem cutDegree_mean (G : SimpleGraph V) (S : Finset V) (v : V) (a : Nat)
    (ha : a+1 ≤ S.card) :
    sampleAvg S (a+1) (fun A => (cutDegree G A v:ℝ)) =
      (a+1:ℝ)/S.card * cutDegree G S v := by
  classical
  let N := neighbors G v ∩ S
  have hN : N ⊆ S := Finset.inter_subset_right
  have heq : ∀ A ⊆ S, (cutDegree G A v:ℝ) = ∑ x ∈ N, if x ∈ A then (1:ℝ) else 0 := by
    intro A hA
    have hset : N.filter (fun x => x ∈ A) = neighbors G v ∩ A := by
      ext x
      simp only [N,Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hA h.2⟩,h.2⟩⟩
    rw [←Finset.sum_filter,hset]
    simp [cutDegree]
  calc
    _ = favg (S.powersetCard (a+1)) (fun A => ∑ x ∈ N, if x ∈ A then (1:ℝ) else 0) := by
      apply favg_congr
      intro A hA
      exact heq A (Finset.mem_powersetCard.mp hA).1
    _ = _ := by
      rw [favg_sum]
      change (∑ x ∈ N, sampleAvg S (a+1) (fun A => if x ∈ A then (1:ℝ) else 0)) = _
      rw [Finset.sum_congr rfl (fun x hx => mean_mem S a x (hN hx) ha)]
      simp [N,cutDegree,mul_comm]

theorem edgeCount_mean (G : SimpleGraph V) (S : Finset V) (a : Nat)
    (ha : a+2 ≤ S.card) :
    sampleAvg S (a+2) (fun A => (edgeCount (G.induce (A : Set V)):ℝ)) =
      ((a+2:ℝ)*(a+1)/(S.card*((S.card:ℝ)-1))) * edgeCount (G.induce (S : Set V)) := by
  classical
  let E := (S ×ˢ S).filter (fun q => G.Adj q.1 q.2)
  have hc : ∀ A ⊆ S, ∑ q ∈ E, (if q.1 ∈ A ∧ q.2 ∈ A then (1:ℝ) else 0) =
      2*(edgeCount (G.induce (A : Set V)):ℝ) := by
    intro A hA
    have hset : E.filter (fun q => q.1 ∈ A ∧ q.2 ∈ A) =
        (A ×ˢ A).filter (fun q => G.Adj q.1 q.2) := by
      ext q
      simp only [E,mem_filter,mem_product]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨⟨hA h.1.1,hA h.1.2⟩,h.2⟩,h.1⟩⟩
    rw [←Finset.sum_filter,hset]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    have h := internal_degree_sum G A
    rw [← Nat.cast_ofNat,← Nat.cast_mul]
    congr 1
    rw [←h]
    simp only [cutDegree_eq_sum]
    rw [←Finset.sum_product']
    simp [Finset.sum_ite]
  let K := (a+2:ℝ)*(a+1)/(S.card*((S.card:ℝ)-1))
  have hleft : favg (S.powersetCard (a+2))
      (fun A => ∑ q ∈ E, if q.1 ∈ A ∧ q.2 ∈ A then (1:ℝ) else 0) =
      2*sampleAvg S (a+2) (fun A => (edgeCount (G.induce (A : Set V)):ℝ)) := by
    unfold sampleAvg
    rw [←favg_mul_const]
    apply favg_congr
    intro A hA
    exact hc A (Finset.mem_powersetCard.mp hA).1
  have hright : favg (S.powersetCard (a+2))
      (fun A => ∑ q ∈ E, if q.1 ∈ A ∧ q.2 ∈ A then (1:ℝ) else 0) =
      (E.card:ℝ)*K := by
    rw [favg_sum]
    change (∑ q ∈ E, sampleAvg S (a+2) (fun A => if q.1 ∈ A ∧ q.2 ∈ A then (1:ℝ) else 0)) = _
    have hq : ∀ q ∈ E, sampleAvg S (a+2) (fun A => if q.1 ∈ A ∧ q.2 ∈ A then (1:ℝ) else 0) = K := by
      intro q hq
      obtain ⟨hmem,hadj⟩ := Finset.mem_filter.mp hq
      obtain ⟨h1,h2⟩ := Finset.mem_product.mp hmem
      exact mean_pair S a q.1 q.2 h1 h2 (G.ne_of_adj hadj) ha
    rw [Finset.sum_congr rfl hq]
    simp
  have hE : (E.card:ℝ) = 2*(edgeCount (G.induce (S : Set V)):ℝ) := by
    have he : ∀ q ∈ E, (if q.1 ∈ S ∧ q.2 ∈ S then (1:ℝ) else 0) = 1 := by
      intro q hq
      simp [(Finset.mem_product.mp (Finset.mem_filter.mp hq).1)]
    have hs := hc S (Finset.Subset.refl S)
    rw [Finset.sum_congr rfl he] at hs
    simpa using hs
  rw [hleft,hE] at hright
  change _ = K * _
  linarith

#print axioms cutDegree_mean
#print axioms edgeCount_mean
#print axioms edgeCount_lip
end Erdos580
