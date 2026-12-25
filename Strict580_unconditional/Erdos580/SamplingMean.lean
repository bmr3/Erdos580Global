import Erdos580.SamplingTail

namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

section
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem favg_sum (S : Finset α) (T : Finset β) (F : α → β → ℝ) :
    favg S (fun x => ∑ y ∈ T, F x y) = ∑ y ∈ T, favg S (fun x => F x y) := by
  unfold favg
  rw [Finset.sum_comm,Finset.sum_div]

theorem filter_powerset_mem (S : Finset α) (n : Nat) (x : α) (hx : x ∈ S) :
    ((S.powersetCard (n+1)).filter (fun A => x ∈ A)).card = (S.card-1).choose n := by
  have he : ((S.powersetCard (n+1)).filter (fun A => x ∈ A)).card =
      ((S.erase x).powersetCard n).card := by
    refine Finset.card_bij' (fun A _ => A.erase x) (fun A _ => insert x A) ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨hm,hxA⟩ := Finset.mem_filter.mp hA
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hm
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase _ hsub,by
        rw [Finset.card_erase_of_mem hxA,hcard]; omega⟩
    · intro A hA
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hA
      have hn : x ∉ A := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset hx (hsub.trans (Finset.erase_subset _ _)),by
          rw [Finset.card_insert_of_notMem hn,hcard]⟩,Finset.mem_insert_self _ _⟩
    · intro A hA
      exact Finset.insert_erase (Finset.mem_filter.mp hA).2
    · intro A hA
      have hn : x ∉ A := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hA).1 h)).1 rfl
      simp [hn]
  rw [he,Finset.card_powersetCard,Finset.card_erase_of_mem hx]

theorem filter_powerset_pair (S : Finset α) (n : Nat) (x y : α)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    ((S.powersetCard (n+2)).filter (fun A => x ∈ A ∧ y ∈ A)).card =
      (S.card-2).choose n := by
  have he : ((S.powersetCard (n+2)).filter (fun A => x ∈ A ∧ y ∈ A)).card =
      (((S.erase x).powersetCard (n+1)).filter (fun A => y ∈ A)).card := by
    refine Finset.card_bij' (fun A _ => A.erase x) (fun A _ => insert x A) ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨hm,hxA,hyA⟩ := Finset.mem_filter.mp hA
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase _ hsub,by rw [Finset.card_erase_of_mem hxA,hcard]; omega⟩,?_⟩
      exact Finset.mem_erase.mpr ⟨hne.symm,hyA⟩
    · intro A hA
      obtain ⟨hm,hyA⟩ := Finset.mem_filter.mp hA
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hm
      have hn : x ∉ A := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset hx (hsub.trans (Finset.erase_subset _ _)),by
          rw [Finset.card_insert_of_notMem hn,hcard]⟩,Finset.mem_insert_self _ _,
        Finset.mem_insert_of_mem hyA⟩
    · intro A hA
      exact Finset.insert_erase (Finset.mem_filter.mp hA).2.1
    · intro A hA
      have hn : x ∉ A := fun h => (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).1 h)).1 rfl
      simp [hn]
  rw [he,filter_powerset_mem _ _ _ (Finset.mem_erase.mpr ⟨hne.symm,hy⟩),
    Finset.card_erase_of_mem hx]
  congr 1 <;> omega


theorem choose_ratio_one (N a : Nat) (ha : a+1 ≤ N) :
    ((N-1).choose a:ℝ)/(N.choose (a+1):ℝ) = (a+1:ℝ)/N := by
  have h := Nat.add_one_mul_choose_eq (N-1) a
  have hn : N-1+1=N := by omega
  rw [hn] at h
  have h' : (N:ℝ)*((N-1).choose a:ℝ) = (a+1:ℝ)*(N.choose (a+1):ℝ) := by exact_mod_cast h.trans (Nat.mul_comm _ _)
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hC : (N.choose (a+1):ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ha).ne'
  apply (div_eq_div_iff hC hN).mpr
  linarith

theorem choose_ratio_two (N a : Nat) (ha : a+2 ≤ N) :
    ((N-2).choose a:ℝ)/(N.choose (a+2):ℝ) =
      (a+2:ℝ)*(a+1)/(N*(N-1)) := by
  have h1 := choose_ratio_one (N-1) a (by omega)
  have h2 := choose_ratio_one N (a+1) ha
  have hn : N-1-1=N-2 := by omega
  rw [hn] at h1
  have hC : ((N-1).choose (a+1):ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show a+1 ≤ N-1 by omega)).ne'
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hN' : ((N-1:Nat):ℝ) = (N:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
  rw [hN'] at h1
  push_cast at h2
  calc
    _ = (((N-2).choose a:ℝ)/((N-1).choose (a+1):ℝ)) *
        (((N-1).choose (a+1):ℝ)/(N.choose (a+2):ℝ)) := by field_simp
    _ = _ := by
      rw [h1,h2]
      have hd : (N:ℝ)-1 ≠ 0 := by rw [←hN']; exact_mod_cast (show N-1 ≠ 0 by omega)
      field_simp
      <;> ring

theorem mean_mem (S : Finset α) (a : Nat) (x : α) (hx : x ∈ S) (ha : a+1 ≤ S.card) :
    sampleAvg S (a+1) (fun A => if x ∈ A then (1:ℝ) else 0) =
      (a+1:ℝ)/S.card := by
  rw [sampleAvg,favg_indicator,filter_powerset_mem S a x hx,Finset.card_powersetCard]
  exact choose_ratio_one _ _ ha

theorem mean_pair (S : Finset α) (a : Nat) (x y : α)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (ha : a+2 ≤ S.card) :
    sampleAvg S (a+2) (fun A => if x ∈ A ∧ y ∈ A then (1:ℝ) else 0) =
      (a+2:ℝ)*(a+1)/(S.card*((S.card:ℝ)-1)) := by
  rw [sampleAvg,favg_indicator,filter_powerset_pair S a x y hx hy hne,Finset.card_powersetCard]
  exact choose_ratio_two _ _ ha

end
#print axioms mean_mem
#print axioms mean_pair
end Erdos580
