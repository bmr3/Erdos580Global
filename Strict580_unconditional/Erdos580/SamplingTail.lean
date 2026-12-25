import Erdos580.SamplingMGF

namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 3000000
variable {α : Type*} [DecidableEq α]

theorem favg_indicator (S : Finset α) (P : α → Prop) [DecidablePred P] :
    favg S (fun x => if P x then (1:ℝ) else 0) = ((S.filter P).card:ℝ)/S.card := by
  simp [favg, Finset.sum_filter]

theorem sample_lower_tail (S : Finset α) (a : Nat) (F : Finset α → ℝ) (c t u : ℝ)
    (hc : 0 ≤ c) (ht : 0 ≤ t) (htc : t*c ≤ 1/8) (ha : a ≤ S.card)
    (hLip : LipOn S F a c) :
    (( (S.powersetCard a).filter (fun A => F A ≤ sampleAvg S a F-u)).card:ℝ) /
      (S.powersetCard a).card ≤ Real.exp ((53/400)*(a:ℝ)*t^2*c^2-t*u) := by
  classical
  let μ := sampleAvg S a F
  let P := S.powersetCard a
  have hmgf := sample_mgf S a F c (-t) hc (by simpa [abs_of_nonneg ht] using htc) ha hLip
  have hpoint : ∀ A ∈ P, (if F A ≤ μ-u then (1:ℝ) else 0) ≤
      Real.exp (-t*u)*Real.exp (-t*(F A-μ)) := by
    intro A hA
    split_ifs with h
    · rw [←Real.exp_add,←Real.exp_zero]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg ht (show 0 ≤ μ-u-F A by linarith)]
    · positivity
  have h := favg_mono P hpoint
  rw [favg_indicator, favg_mul_const] at h
  change _ ≤ Real.exp (-t*u) * sampleAvg S a (fun A => Real.exp (-t*(F A-μ))) at h
  convert h.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)) using 1
  rw [←Real.exp_add]
  congr 1
  ring

#print axioms sample_lower_tail
end Erdos580
