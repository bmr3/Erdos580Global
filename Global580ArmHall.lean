import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic

/-! Two-step arm assignment by ordinary Hall. All sets are finite.
The input arms may have repeated centre-neighbour lists.
No flow library or computation is used. -/
namespace Global580
open Finset Function
open scoped Classical

theorem arm_hall {A U R : Type*} [Fintype A] [Fintype U] [Fintype R]
    (C : A → Finset U) (N : U → Finset R) (m : ℕ)
    (hrows : Fintype.card A ≤ Fintype.card R)
    (hpair : ∀ i x, Fintype.card A ≤
      ((C i).filter (fun u => x ∈ N u)).card + m)
    (hgood : ∀ i, Fintype.card A ≤
      ((C i).filter (fun u => m ≤ (N u).card)).card) :
    ∃ c : A → U, ∃ r : A → R, Injective c ∧ Injective r ∧
      ∀ i, c i ∈ C i ∧ r i ∈ N (c i) := by
  classical
  let D : A ⊕ U → Finset (U ⊕ R) := fun x => match x with
    | .inl i => (C i).disjSum ∅
    | .inr u => ({u} : Finset U).disjSum (N u)
  have hHall : ∀ E : Finset (A ⊕ U), E.card ≤ (E.biUnion D).card := by
    intro E
    let I := E.toLeft
    let V := E.toRight
    let B := V.biUnion N
    let M := (I.biUnion C) ∪ V
    have hMB : M.disjSum B ⊆ E.biUnion D := by
      intro z hz
      cases z with
      | inl u =>
        have hu : u ∈ M := Finset.inl_mem_disjSum.mp hz
        rcases Finset.mem_union.mp hu with hi | hv
        · obtain ⟨i, hii, hci⟩ := Finset.mem_biUnion.mp hi
          exact Finset.mem_biUnion.mpr ⟨Sum.inl i, by simpa [I] using hii, by simp [D, hci]⟩
        · exact Finset.mem_biUnion.mpr ⟨Sum.inr u, by simpa [V] using hv, by simp [D]⟩
      | inr x =>
        obtain ⟨u, hu, hx⟩ := Finset.mem_biUnion.mp (Finset.inr_mem_disjSum.mp hz : x ∈ B)
        exact Finset.mem_biUnion.mpr ⟨Sum.inr u, by simpa [V] using hu, by simp [D, hx]⟩
    have hM : V ⊆ M := Finset.subset_union_right
    have hMV := Finset.card_le_card hM
    have hcard := Finset.card_le_card hMB
    rw [Finset.card_disjSum] at hcard
    have hE : I.card + V.card = E.card := Finset.card_toLeft_add_card_toRight
    have hI : I.card ≤ Fintype.card A := Finset.card_le_univ I
    by_cases hbig : Fintype.card A ≤ B.card
    · omega
    by_cases hzero : I = ∅
    · simp [hzero] at hE
      omega
    have hIn : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hzero
    obtain ⟨i, hi⟩ := hIn
    have hCi : C i ⊆ M := by
      intro u hu
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi, hu⟩)
    have pack : ∀ S : Finset U, S ⊆ C i → Disjoint S V → S.card + V.card ≤ M.card := by
      intro S hS hdis
      have hsub : S ∪ V ⊆ M := Finset.union_subset (hS.trans hCi) hM
      simpa [Finset.card_union_of_disjoint hdis] using Finset.card_le_card hsub
    by_cases hm : m ≤ B.card
    · have hlt : B.card < (Finset.univ : Finset R).card := by
        simpa using (show B.card < Fintype.card R by omega)
      obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      let S := (C i).filter (fun u => x ∈ N u)
      have hdis : Disjoint S V := Finset.disjoint_left.mpr (by
        intro u hu hv
        exact hx (Finset.mem_biUnion.mpr ⟨u, hv, (Finset.mem_filter.mp hu).2⟩))
      have hp := pack S (Finset.filter_subset _ _) hdis
      have hs : Fintype.card A ≤ S.card + m := hpair i x
      omega
    · let S := (C i).filter (fun u => m ≤ (N u).card)
      have hdis : Disjoint S V := Finset.disjoint_left.mpr (by
        intro u hu hv
        have hn : N u ⊆ B := fun x hx => Finset.mem_biUnion.mpr ⟨u, hv, hx⟩
        have hle := Finset.card_le_card hn
        have hge := (Finset.mem_filter.mp hu).2
        omega)
      have hp := pack S (Finset.filter_subset _ _) hdis
      have hs : Fintype.card A ≤ S.card := hgood i
      omega
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' D).mp hHall
  have hc : ∀ i : A, ∃ u : U, f (Sum.inl i) = Sum.inl u ∧ u ∈ C i := by
    intro i
    have hh := hmem (Sum.inl i)
    cases he : f (Sum.inl i) with
    | inl u =>
      refine ⟨u, rfl, ?_⟩
      simpa [D, he] using hh
    | inr x => simp [D, he] at hh
  choose c hce hcm using hc
  have hr : ∀ i : A, ∃ x : R, f (Sum.inr (c i)) = Sum.inr x ∧ x ∈ N (c i) := by
    intro i
    have hh := hmem (Sum.inr (c i))
    cases he : f (Sum.inr (c i)) with
    | inl u =>
      have hu : u = c i := by simpa [D, he] using hh
      have heq : f (Sum.inl i) = f (Sum.inr (c i)) := by rw [hce i, he, hu]
      have bad := hf heq
      cases bad
    | inr x =>
      refine ⟨x, rfl, ?_⟩
      simpa [D, he] using hh
  choose r hre hrm using hr
  refine ⟨c, r, ?_, ?_, fun i => ⟨hcm i, hrm i⟩⟩
  · intro i j hij
    have he : f (Sum.inl i) = f (Sum.inl j) := by rw [hce i, hce j, hij]
    exact Sum.inl.inj (hf he)
  · intro i j hij
    have he : f (Sum.inr (c i)) = f (Sum.inr (c j)) := by rw [hre i, hre j, hij]
    have hcij := Sum.inr.inj (hf he)
    have he' : f (Sum.inl i) = f (Sum.inl j) := by rw [hce i, hce j, hcij]
    exact Sum.inl.inj (hf he')

#print axioms arm_hall
end Global580
