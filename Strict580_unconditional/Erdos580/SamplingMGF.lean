import Erdos580.FiniteMGF

namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 3000000

variable {α : Type*} [DecidableEq α]

def LipOn (S : Finset α) (F : Finset α → ℝ) (a : Nat) (c : ℝ) : Prop :=
  ∀ A ⊆ S, A.card < a → ∀ x ∈ S, ∀ y ∈ S, |F (insert x A) - F (insert y A)| ≤ c

theorem swap_erase (S : Finset α) {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    (S.erase x).map (Equiv.swap x y).toEmbedding = S.erase y := by
  ext z
  rw [Finset.mem_map_equiv]
  by_cases hxy : x = y
  · subst y
    simp
  by_cases hzx : z = x
  · subst z
    simp [Equiv.swap_apply_def, hxy, hx, hy, Ne.symm hxy]
  by_cases hzy : z = y
  · subst z
    simp [Equiv.swap_apply_def, hxy, Ne.symm hxy]
  simp [Equiv.swap_apply_def, hzx, hzy]

theorem swap_insert_mem (A : Finset α) {x y : α} (hnx : x ∉ A) (hy : y ∈ A)
    (hxy : x ≠ y) :
    insert y (A.map (Equiv.swap x y).toEmbedding) = insert x A := by
  ext z
  simp only [Finset.mem_insert, Finset.mem_map_equiv]
  by_cases hzx : z = x
  · subst z
    simp [Equiv.swap_apply_def, hxy, Ne.symm hxy, hy]
  by_cases hzy : z = y
  · subst z
    simp [hy]
  simp [Equiv.swap_apply_def, hzx, hzy]

theorem swap_map_eq (A : Finset α) {x y : α} (hx : x ∉ A) (hy : y ∉ A) :
    A.map (Equiv.swap x y).toEmbedding = A := by
  ext z
  rw [Finset.mem_map_equiv]
  by_cases hzx : z = x
  · subst z
    simp [Equiv.swap_apply_def, hx, hy]
  by_cases hzy : z = y
  · subst z
    simp [Equiv.swap_apply_def, hx, hy]
  simp [Equiv.swap_apply_def, hzx, hzy]

theorem conditional_diameter (S : Finset α) (F : Finset α → ℝ) (a : Nat) (c : ℝ)
    (hc : 0 ≤ c) (ha : a+1 ≤ S.card) (hLip : LipOn S F (a+1) c) :
    ∀ x ∈ S, ∀ y ∈ S,
      |sampleAvg (S.erase x) a (fun A => F (insert x A)) -
        sampleAvg (S.erase y) a (fun A => F (insert y A))| ≤ c := by
  intro x hx y hy
  classical
  by_cases hxy : x=y
  · subst y
    simpa using hc
  let P := (S.erase x).powersetCard a
  have hP : P.Nonempty := Finset.powersetCard_nonempty.mpr (by
    rw [Finset.card_erase_of_mem hx]; omega)
  let e := (Equiv.swap x y).toEmbedding
  have he : P.map ((Finset.mapEmbedding e).toEmbedding) = (S.erase y).powersetCard a := by
    dsimp [P,e]
    rw [← Finset.powersetCard_map,swap_erase S hx hy]
  unfold sampleAvg
  change |favg P (fun A => F (insert x A)) -
    favg ((S.erase y).powersetCard a) (fun A => F (insert y A))| ≤ c
  rw [←he, favg_map,←favg_sub]
  apply abs_le.mpr
  have hbound : ∀ A ∈ P, |F (insert x A) - F (insert y (A.map e))| ≤ c := by
    intro A hA
    obtain ⟨hs,ha'⟩ := Finset.mem_powersetCard.mp hA
    have hnx : x ∉ A := fun h => (Finset.mem_erase.mp (hs h)).1 rfl
    by_cases hAy : y ∈ A
    · rw [show insert y (A.map e) = insert x A from swap_insert_mem A hnx hAy hxy]
      simpa using hc
    · rw [show A.map e=A from swap_map_eq A hnx hAy]
      exact hLip A (hs.trans (Finset.erase_subset _ _)) (by omega) x hx y hy
  constructor
  · exact const_le_favg P hP _ _ (fun A hA => (abs_le.mp (hbound A hA)).1)
  · exact favg_le_const P hP _ _ (fun A hA => (abs_le.mp (hbound A hA)).2)

theorem lipOn_insert (S : Finset α) (F : Finset α → ℝ) (a : Nat) (c : ℝ)
    (hLip : LipOn S F (a+1) c) {x : α} (hx : x ∈ S) :
    LipOn (S.erase x) (fun A => F (insert x A)) a c := by
  intro A hA ha y hy z hz
  have hB : insert x A ⊆ S := Finset.insert_subset hx (hA.trans (Finset.erase_subset _ _))
  have hcard : (insert x A).card < a+1 := by
    have h := Finset.card_insert_le x A
    omega
  simpa only [Finset.insert_comm x] using hLip (insert x A) hB hcard y
    (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz)

theorem sample_mgf (S : Finset α) (a : Nat) (F : Finset α → ℝ) (c t : ℝ)
    (hc : 0 ≤ c) (ht : |t| * c ≤ 1/8) (ha : a ≤ S.card)
    (hLip : LipOn S F a c) :
    sampleAvg S a (fun A => Real.exp (t*(F A-sampleAvg S a F))) ≤
      Real.exp ((53/400)*(a:ℝ)*t^2*c^2) := by
  induction a generalizing S F with
  | zero => simp [sampleAvg,favg,Finset.powersetCard_zero]
  | succ a ih =>
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let M := fun x => sampleAvg (S.erase x) a (fun A => F (insert x A))
    let μ := sampleAvg S (a+1) F
    have hm : μ = favg S M := sampleAvg_recursion S a F ha
    rw [sampleAvg_recursion S a _ ha]
    change favg S (fun x => sampleAvg (S.erase x) a
      (fun A => Real.exp (t*(F (insert x A)-μ)))) ≤ _
    let C := (53/400 : ℝ)*t^2*c^2
    have hpoint : ∀ x ∈ S, sampleAvg (S.erase x) a
        (fun A => Real.exp (t*(F (insert x A)-μ))) ≤
        Real.exp ((a:ℝ)*C)*Real.exp (t*(M x-μ)) := by
      intro x hx
      have hrec := ih (S.erase x) (fun A => F (insert x A))
        (by rw [Finset.card_erase_of_mem hx]; omega) (lipOn_insert S F a c hLip hx)
      change sampleAvg (S.erase x) a
        (fun A => Real.exp (t*(F (insert x A)-M x))) ≤ _ at hrec
      have heq : sampleAvg (S.erase x) a
          (fun A => Real.exp (t*(F (insert x A)-μ))) =
          Real.exp (t*(M x-μ)) * sampleAvg (S.erase x) a
            (fun A => Real.exp (t*(F (insert x A)-M x))) := by
        unfold sampleAvg
        rw [←favg_mul_const]
        apply favg_congr
        intro A hA
        rw [←Real.exp_add]
        congr 1
        ring
      rw [heq, mul_comm]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      convert hrec using 1
      congr 1
      dsimp [C]
      ring
    calc
      _ ≤ favg S (fun x => Real.exp ((a:ℝ)*C)*Real.exp (t*(M x-μ))) := favg_mono S hpoint
      _ = Real.exp ((a:ℝ)*C) * favg S (fun x => Real.exp (t*(M x-μ))) := favg_mul_const _ _ _
      _ ≤ Real.exp ((a:ℝ)*C)*Real.exp C := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        rw [hm]
        exact favg_mgf_range S hS M c t hc ht (conditional_diameter S F a c hc ha hLip)
      _ = _ := by
        rw [←Real.exp_add]
        congr 1
        dsimp [C]
        push_cast
        ring

#print axioms sample_mgf
end Erdos580
