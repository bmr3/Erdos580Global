import Erdos580.TreePlan
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

noncomputable def favg {α : Type*} (S : Finset α) (F : α → ℝ) : ℝ :=
  (∑ x ∈ S, F x) / S.card

section Average
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem favg_congr (S : Finset α) {F G : α → ℝ} (h : ∀ x ∈ S, F x = G x) :
    favg S F = favg S G := by
  unfold favg
  rw [Finset.sum_congr rfl h]

theorem favg_mono (S : Finset α) {F G : α → ℝ} (h : ∀ x ∈ S, F x ≤ G x) :
    favg S F ≤ favg S G := by
  unfold favg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (by positivity)

theorem favg_const (S : Finset α) (hs : S.Nonempty) (c : ℝ) :
    favg S (fun _ => c) = c := by
  have h : (S.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  simp only [favg, Finset.sum_const, nsmul_eq_mul]
  field_simp

theorem favg_add (S : Finset α) (F G : α → ℝ) :
    favg S (fun x => F x + G x) = favg S F + favg S G := by
  simp [favg, Finset.sum_add_distrib, add_div]

theorem favg_sub (S : Finset α) (F G : α → ℝ) :
    favg S (fun x => F x - G x) = favg S F - favg S G := by
  simp [favg, Finset.sum_sub_distrib, sub_div]

theorem favg_mul_const (S : Finset α) (F : α → ℝ) (c : ℝ) :
    favg S (fun x => c * F x) = c * favg S F := by
  simp [favg, ← Finset.mul_sum, mul_div_assoc]

theorem favg_map (S : Finset α) (e : α ↪ β) (F : β → ℝ) :
    favg (S.map e) F = favg S (fun x => F (e x)) := by simp [favg]

theorem favg_le_const (S : Finset α) (hS : S.Nonempty) (F : α → ℝ) (b : ℝ)
    (h : ∀ x ∈ S, F x ≤ b) : favg S F ≤ b := by
  rw [← favg_const S hS b]
  exact favg_mono S h

theorem const_le_favg (S : Finset α) (hS : S.Nonempty) (F : α → ℝ) (b : ℝ)
    (h : ∀ x ∈ S, b ≤ F x) : b ≤ favg S F := by
  rw [← favg_const S hS b]
  exact favg_mono S h

/-- For uniformly chosen fixed-size subsets, first choose a marked element
and then the remaining subset. This is exact double counting, not an
independence assumption. -/
theorem powerset_sum_recursion (S : Finset α) (a : Nat) (F : Finset α → ℝ) :
    (∑ x ∈ S, ∑ A ∈ (S.erase x).powersetCard a, F (insert x A)) =
      (a+1 : ℝ) * ∑ B ∈ S.powersetCard (a+1), F B := by
  classical
  rw [Finset.sum_sigma' S (fun x => (S.erase x).powersetCard a) (fun x A => F (insert x A))]
  have h : (∑ q ∈ S.sigma (fun x => (S.erase x).powersetCard a), F (insert q.1 q.2)) =
      ∑ q ∈ (S.powersetCard (a+1)).sigma (fun B => B), F q.1 := by
    apply Finset.sum_bij (fun q _ => ⟨insert q.1 q.2, q.1⟩)
    · intro q hq
      obtain ⟨hx,hA⟩ := Finset.mem_sigma.mp hq
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hA
      have hnot : q.1 ∉ q.2 := fun hm => (Finset.mem_erase.mp (hsub hm)).1 rfl
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,Finset.mem_insert_self _ _⟩
      · exact Finset.insert_subset hx (hsub.trans (Finset.erase_subset _ _))
      · rw [Finset.card_insert_of_notMem hnot,hcard]
    · intro q₁ h₁ q₂ h₂ he
      have hsame : q₁.1 = q₂.1 := congrArg (fun q : Sigma (fun _ : Finset α => α) => q.2) he
      have hA := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h₁).2).1
      have hB := (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp h₂).2).1
      have hnA : q₁.1 ∉ q₁.2 := fun h => (Finset.mem_erase.mp (hA h)).1 rfl
      have hnB : q₂.1 ∉ q₂.2 := fun h => (Finset.mem_erase.mp (hB h)).1 rfl
      have hset := congrArg Sigma.fst he
      have heq : q₁.2=q₂.2 := by
        have hErase := congrArg (fun C : Finset α => C.erase q₁.1) hset
        have hAn : q₂.1 ∉ q₁.2 := hsame ▸ hnA
        simpa [hsame,hAn,hnB] using hErase
      cases q₁; cases q₂
      simp_all
    · intro q hq
      obtain ⟨hB,hx⟩ := Finset.mem_sigma.mp hq
      obtain ⟨hs,hc⟩ := Finset.mem_powersetCard.mp hB
      refine ⟨⟨q.2,q.1.erase q.2⟩,?_,?_⟩
      · apply Finset.mem_sigma.mpr
        refine ⟨hs hx,Finset.mem_powersetCard.mpr ⟨?_,?_⟩⟩
        · exact Finset.erase_subset_erase _ hs
        · rw [Finset.card_erase_of_mem hx,hc]; omega
      · simp [Finset.insert_erase hx]
    · intro q _
      rfl
  rw [h,Finset.sum_sigma]
  simp only [Finset.sum_const,nsmul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B hB
  rw [(Finset.mem_powersetCard.mp hB).2]
  push_cast
  rfl

noncomputable def sampleAvg (S : Finset α) (a : Nat) (F : Finset α → ℝ) : ℝ :=
  favg (S.powersetCard a) F

theorem sampleAvg_recursion (S : Finset α) (a : Nat) (F : Finset α → ℝ)
    (ha : a+1 ≤ S.card) :
    sampleAvg S (a+1) F =
      favg S (fun x => sampleAvg (S.erase x) a (fun A => F (insert x A))) := by
  classical
  have hp : 0 < S.card := by omega
  have hca : 0 < (S.card-1).choose a := Nat.choose_pos (by omega)
  have hcb : 0 < S.card.choose (a+1) := Nat.choose_pos ha
  have haux : (S.card : ℝ)*((S.card-1).choose a : ℝ) =
      (a+1 : ℝ)*(S.card.choose (a+1) : ℝ) := by
    have h := Nat.add_one_mul_choose_eq (S.card-1) a
    have heq : S.card-1+1=S.card := by omega
    rw [heq] at h
    exact_mod_cast h.trans (Nat.mul_comm _ _)
  unfold sampleAvg favg
  simp only [Finset.card_powersetCard]
  have hsum :
      (∑ x ∈ S, (∑ A ∈ (S.erase x).powersetCard a, F (insert x A)) /
        (Nat.choose (S.erase x).card a : ℝ)) =
      (∑ x ∈ S, ∑ A ∈ (S.erase x).powersetCard a, F (insert x A)) /
        ((S.card-1).choose a : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.card_erase_of_mem hx]
  rw [hsum,powerset_sum_recursion]
  have hpa : (S.card : ℝ) ≠ 0 := by positivity
  have hqa : ((S.card-1).choose a : ℝ) ≠ 0 := by positivity
  have hqb : (S.card.choose (a+1) : ℝ) ≠ 0 := by positivity
  field_simp
  linear_combination (∑ B ∈ S.powersetCard (a+1), F B) * haux

end Average

#print axioms powerset_sum_recursion
#print axioms sampleAvg_recursion
end Erdos580
