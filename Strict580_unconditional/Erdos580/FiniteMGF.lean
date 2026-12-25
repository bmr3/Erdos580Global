import Erdos580.FiniteSampling

namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 3000000

theorem exp_small_upper (x : ℝ) (hx : |x| ≤ 1/8) :
    Real.exp x ≤ 1 + x + (53/100)*x^2 := by
  have h := Real.exp_bound (x:=x) (n:=4) (by linarith : |x| ≤ 1) (by decide)
  norm_num [Finset.sum_range_succ] at h
  have h' := (abs_le.mp h).2
  have hab := abs_le.mp hx
  have hs := sq_abs x
  have h3 : x^3 ≤ x^2 / 8 := by
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1/8-x by linarith)]
  have h4 : |x|^4 ≤ x^2/64 := by
    have hsq : |x|^2 ≤ 1/64 := by
      nlinarith [mul_nonneg (abs_nonneg x) (show 0 ≤ 1/8-|x| by linarith)]
    nlinarith [mul_nonneg (sq_nonneg |x|) (show 0 ≤ 1/64-|x|^2 by linarith)]
  nlinarith

section
variable {α : Type*} [DecidableEq α]

theorem favg_centered (S : Finset α) (hS : S.Nonempty) (F : α → ℝ) :
    favg S (fun x => F x - favg S F) = 0 := by
  rw [favg_sub, favg_const S hS, sub_self]

theorem favg_variance_of_interval (S : Finset α) (hS : S.Nonempty) (F : α → ℝ)
    (a b : ℝ) (ha : ∀ x ∈ S, a ≤ F x) (hb : ∀ x ∈ S, F x ≤ b) :
    favg S (fun x => (F x - favg S F)^2) ≤ (b-a)^2/4 := by
  let m := favg S F
  let q := (a+b)/2
  have hpoint : ∀ x ∈ S, (F x - q)^2 ≤ (b-a)^2/4 := by
    intro x hx
    dsimp [q]
    nlinarith [mul_nonneg (sub_nonneg.mpr (ha x hx)) (sub_nonneg.mpr (hb x hx))]
  have h := favg_le_const S hS (fun x => (F x-q)^2) ((b-a)^2/4) hpoint
  have heq : favg S (fun x => (F x-q)^2) =
      favg S (fun x => (F x-m)^2) + (m-q)^2 := by
    calc
      _ = favg S (fun x => (F x-m)^2 + (2*(m-q)*(F x-m) + (m-q)^2)) := by
        apply favg_congr
        intro x hx
        ring
      _ = _ := by
        rw [favg_add, favg_add, favg_mul_const, favg_const S hS]
        have hz : favg S (fun x => F x-m) = 0 := favg_centered S hS F
        rw [hz]
        ring
  rw [heq] at h
  dsimp [m] at *
  linarith [sq_nonneg (favg S F-q)]

theorem favg_mgf_range (S : Finset α) (hS : S.Nonempty) (F : α → ℝ)
    (c t : ℝ) (hc : 0 ≤ c) (hl : |t| * c ≤ 1/8)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |F x - F y| ≤ c) :
    favg S (fun x => Real.exp (t * (F x - favg S F))) ≤
      Real.exp ((53/400)*t^2*c^2) := by
  classical
  let a := (S.image F).min' (hS.image F)
  let b := (S.image F).max' (hS.image F)
  have ha : ∀ x ∈ S, a ≤ F x := fun x hx => Finset.min'_le _ _ (Finset.mem_image_of_mem F hx)
  have hb : ∀ x ∈ S, F x ≤ b := fun x hx => Finset.le_max' _ _ (Finset.mem_image_of_mem F hx)
  have ha' : a ∈ S.image F := Finset.min'_mem _ _
  have hb' : b ∈ S.image F := Finset.max'_mem _ _
  obtain ⟨x,hx,hxa⟩ := Finset.mem_image.mp ha'
  obtain ⟨y,hy,hyb⟩ := Finset.mem_image.mp hb'
  have hab : a ≤ b := hxa ▸ hb x hx
  have hba : b-a ≤ c := by
    rw [←hxa,←hyb]
    exact (abs_le.mp (hdiam y hy x hx)).2
  let m := favg S F
  have ham : a ≤ m := const_le_favg S hS F a ha
  have hmb : m ≤ b := favg_le_const S hS F b hb
  have hpoint : ∀ z ∈ S, |t * (F z-m)| ≤ 1/8 := by
    intro z hz
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left _ (abs_nonneg t)).trans hl
    exact abs_le.mpr ⟨by linarith [ha z hz], by linarith [hb z hz]⟩
  have hvar := favg_variance_of_interval S hS F a b ha hb
  have hvar' : favg S (fun x => (F x-m)^2) ≤ c^2/4 := by
    change favg S (fun x => (F x-m)^2) ≤ (b-a)^2/4 at hvar
    have hsq : (b-a)^2 ≤ c^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hba) (show 0 ≤ c+(b-a) by linarith)]
    linarith
  calc
    _ ≤ favg S (fun x => 1 + t*(F x-m) + (53/100)*(t*(F x-m))^2) :=
      favg_mono S (fun z hz => exp_small_upper _ (hpoint z hz))
    _ = 1 + ((53/100)*t^2)*favg S (fun x => (F x-m)^2) := by
      rw [favg_add,favg_add,favg_const S hS,favg_mul_const]
      have hz : favg S (fun x => F x-m) = 0 := favg_centered S hS F
      rw [hz]
      have hsq : favg S (fun x => (t*(F x-m))^2) =
          t^2*favg S (fun x => (F x-m)^2) := by
        rw [← favg_mul_const]
        apply favg_congr
        intro x hx
        ring
      rw [favg_mul_const,hsq]
      ring
    _ ≤ 1 + (53/400)*t^2*c^2 := by
      nlinarith [mul_le_mul_of_nonneg_left hvar' (show 0 ≤ (53/100)*t^2 by positivity)]
    _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp ((53/400)*t^2*c^2)

end
#print axioms exp_small_upper
#print axioms favg_mgf_range
end Erdos580
