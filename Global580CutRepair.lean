import Global580LinearRepair
import Mathlib.Algebra.Group.End

namespace Global580
open Finset Function
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {A : Type*} [Fintype A]

/-- A colour on a rooted forest with the matching edges contracted:
exactly the nonmatching forest edges change colour. -/
noncomputable def rootColor (p : A → A) (J M : Finset A) (rank : A → ℕ)
    (hlt : ∀ x ∈ J, rank (p x) < rank x) (x : A) : Bool :=
  if hx : x ∈ J then
    if x ∈ M then rootColor p J M rank hlt (p x)
    else !(rootColor p J M rank hlt (p x))
  else false
termination_by rank x
decreasing_by all_goals exact hlt x hx

theorem rootColor_same (p : A → A) (J M : Finset A) (rank : A → ℕ)
    (hlt : ∀ x ∈ J, rank (p x) < rank x) (x : A)
    (hx : x ∈ J) (hm : x ∈ M) :
    rootColor p J M rank hlt x = rootColor p J M rank hlt (p x) := by
  rw [rootColor]
  simp [hx, hm]

theorem rootColor_diff (p : A → A) (J M : Finset A) (rank : A → ℕ)
    (hlt : ∀ x ∈ J, rank (p x) < rank x) (x : A)
    (hx : x ∈ J) (hm : x ∉ M) :
    rootColor p J M rank hlt x ≠ rootColor p J M rank hlt (p x) := by
  rw [rootColor]
  simp [hx, hm]

/-- Swap every edge in a packing, fixing all other vertices. -/
theorem pack_swap (p : A → A) (N : Finset A)
    (hp : Pack (id : A → A) p N) :
    ∃ σ : Equiv.Perm A,
      (∀ x ∈ support (id : A → A) p N,
        σ x ∈ support (id : A → A) p N ∧ Adj p N (σ x) x) ∧
      (∀ x ∉ support (id : A → A) p N, σ x = x) := by
  classical
  let D := support (id : A → A) p N
  let f : N × Bool → D := fun i => ⟨endpoint id p N i, by
    rcases i with ⟨⟨j,hj⟩, b⟩
    cases b <;> apply mem_support.mpr <;> exact ⟨j,hj,by simp [endpoint]⟩⟩
  have hf : Injective f := fun _ _ h => endpoint_injective hp (congrArg Subtype.val h)
  have hs : Surjective f := by
    intro x
    obtain ⟨j,hj,he⟩ := mem_support.mp x.property
    rcases he with he | he
    · exact ⟨(⟨j,hj⟩,true),Subtype.ext (by simpa [f,endpoint] using he.symm)⟩
    · exact ⟨(⟨j,hj⟩,false),Subtype.ext (by simpa [f,endpoint] using he.symm)⟩
  let e : N × Bool ≃ D := Equiv.ofBijective f ⟨hf,hs⟩
  let flip : Equiv.Perm (N × Bool) :=
    ⟨fun i => (i.1,!i.2), fun i => (i.1,!i.2),
     by intro i; cases i.2 <;> simp, by intro i; cases i.2 <;> simp⟩
  let s : Equiv.Perm D := (e.symm.trans flip).trans e
  let σ : Equiv.Perm A := Equiv.Perm.ofSubtype s
  refine ⟨σ, ?_, ?_⟩
  · intro x hx
    let j := e.symm ⟨x,hx⟩
    have he : e j = ⟨x,hx⟩ := e.apply_symm_apply _
    have hσ : σ x = (e (flip j)).val := by
      rw [Equiv.Perm.ofSubtype_apply_of_mem s hx]
      rfl
    have hxx : (e j).val = x := congrArg Subtype.val he
    refine ⟨hσ ▸ (e (flip j)).property, ?_⟩
    rw [hσ, ←hxx]
    rcases j with ⟨⟨i,hi⟩,b⟩
    cases b
    · exact Or.inl ⟨hi,rfl⟩
    · exact Or.inr ⟨hi,rfl⟩
  · intro x hx
    exact Equiv.Perm.ofSubtype_apply_of_not_mem s hx

noncomputable def cutEdges (p : A → A) (J N : Finset A) : Finset A :=
  J.filter fun i =>
    (i ∈ support (id : A → A) p N ∧ p i ∉ support (id : A → A) p N) ∨
    (i ∉ support (id : A → A) p N ∧ p i ∈ support (id : A → A) p N)

theorem cut_repair (p : A → A) (J N : Finset A) (hNJ : N ⊆ J)
    (hN : Pack (id : A → A) p N) :
    ∃ σ : Equiv.Perm A, (cutEdges p J N) ⊆
      J.filter (fun i => DistTwo p J (σ i) (σ (p i))) := by
  obtain ⟨σ,hm,hf⟩ := pack_swap p N hN
  refine ⟨σ,?_⟩
  intro i hi
  have hh := mem_filter.mp hi
  refine mem_filter.mpr ⟨hh.1,?_⟩
  have mono : ∀ {x y}, Adj p N x y → Adj p J x y := by
    intro x y h
    rcases h with h | h
    · exact Or.inl ⟨hNJ h.1,h.2⟩
    · exact Or.inr ⟨hNJ h.1,h.2⟩
  rcases hh.2 with h | h
  · rw [hf _ h.2]
    refine ⟨?_,i,mono (hm _ h.1).2,Or.inr ⟨hh.1,rfl⟩⟩
    exact fun he => h.2 (he ▸ (hm _ h.1).1)
  · rw [hf _ h.1]
    refine ⟨?_,p i,Or.inl ⟨hh.1,rfl⟩,mono (hm _ h.2).2⟩
    exact fun he => h.1 (he.symm ▸ (hm _ h.2).1)

/-- Three candidate pack-swaps recover a cut of at least two thirds of
the edges outside a maximum packing. -/
theorem two_thirds_repair (p : A → A) (J M : Finset A) (rank : A → ℕ)
    (hlt : ∀ x ∈ J, rank (p x) < rank x)
    (hMJ : M ⊆ J) (hM : Pack (id : A → A) p M)
    (hmax : ∀ N ⊆ J, Pack (id : A → A) p N → N.card ≤ M.card)
    (m : ℕ) (hsize : 3*m + 2*M.card ≤ 2*J.card) :
    ∃ σ : Equiv.Perm A, m ≤ (J.filter (fun i => DistTwo p J (σ i) (σ (p i)))).card := by
  classical
  let D := support (id : A → A) p M
  let c := rootColor p J M rank hlt
  let M₀ := M.filter (fun i => c i = false)
  let M₁ := M.filter (fun i => c i = true)
  have hm0 : M₀ ⊆ M := filter_subset _ _
  have hm1 : M₁ ⊆ M := filter_subset _ _
  have same : ∀ i ∈ M, c i = c (p i) := fun i hi => rootColor_same p J M rank hlt i (hMJ hi) hi
  have diff : ∀ i ∈ J, i ∉ M → c i ≠ c (p i) := fun i hi hm => rootColor_diff p J M rank hlt i hi hm
  have s0 : ∀ x, x ∈ support (id : A → A) p M₀ ↔ x ∈ D ∧ c x = false := by
    intro x
    constructor
    · intro hx
      obtain ⟨i,hi,he⟩ := mem_support.mp hx
      have hh := mem_filter.mp hi
      refine ⟨mem_support.mpr ⟨i,hh.1,he⟩,?_⟩
      rcases he with rfl | rfl
      · exact hh.2
      · exact (same i hh.1).symm.trans hh.2
    · rintro ⟨hx,hcx⟩
      obtain ⟨i,hi,he⟩ := mem_support.mp hx
      refine mem_support.mpr ⟨i,mem_filter.mpr ⟨hi,?_⟩,he⟩
      rcases he with rfl | rfl
      · exact hcx
      · exact (same i hi).trans hcx
  have s1 : ∀ x, x ∈ support (id : A → A) p M₁ ↔ x ∈ D ∧ c x = true := by
    intro x
    constructor
    · intro hx
      obtain ⟨i,hi,he⟩ := mem_support.mp hx
      have hh := mem_filter.mp hi
      refine ⟨mem_support.mpr ⟨i,hh.1,he⟩,?_⟩
      rcases he with rfl | rfl
      · exact hh.2
      · exact (same i hh.1).symm.trans hh.2
    · rintro ⟨hx,hcx⟩
      obtain ⟨i,hi,he⟩ := mem_support.mp hx
      refine mem_support.mpr ⟨i,mem_filter.mpr ⟨hi,?_⟩,he⟩
      rcases he with rfl | rfl
      · exact hcx
      · exact (same i hi).trans hcx
  let I := (J \ M).filter (fun i => i ∈ D ∧ p i ∈ D)
  let C := cutEdges p J M
  let C₀ := cutEdges p J M₀
  let C₁ := cutEdges p J M₁
  have cover : ∀ i ∈ J, i ∈ D ∨ p i ∈ D := by
    intro i hi
    have hne : i ≠ p i := by
      intro he
      have := hlt i hi
      rw [←he] at this
      omega
    exact pack_cover hMJ hM hmax hi hne
  have hpart : J \ M ⊆ C ∪ I := by
    intro i hi
    have hh := mem_sdiff.mp hi
    rcases cover i hh.1 with hd | hd
    · by_cases hp : p i ∈ D
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,hd,hp⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hh.1,Or.inl ⟨hd,hp⟩⟩)
    · by_cases hp : i ∈ D
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,hp,hd⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hh.1,Or.inr ⟨hp,hd⟩⟩)
  have hu : J \ M ⊆ C₀ ∪ C₁ := by
    intro i hi
    have hh := mem_sdiff.mp hi
    have hd := cover i hh.1
    have hv := diff i hh.1 hh.2
    change i ∈ cutEdges p J M₀ ∪ cutEdges p J M₁
    simp only [mem_union,cutEdges,mem_filter,s0,s1]
    cases hc : c i <;> cases hc' : c (p i) <;> simp_all <;> first | tauto | exact (cover i hh.1).symm
  have hi : I ⊆ C₀ ∩ C₁ := by
    intro i hi
    have hh := mem_filter.mp hi
    have hj := mem_sdiff.mp hh.1
    have hv := diff i hj.1 hj.2
    change i ∈ cutEdges p J M₀ ∩ cutEdges p J M₁
    simp only [mem_inter,cutEdges,mem_filter,s0,s1]
    cases hc : c i <;> cases hc' : c (p i) <;> simp_all <;> tauto
  have hcard := card_sdiff_add_card_eq_card hMJ
  have hp := card_le_card hpart
  have hp' := card_union_le C I
  have hcu := card_le_card hu
  have hci := card_le_card hi
  have hadd := card_union_add_card_inter C₀ C₁
  have hchoose : m ≤ C.card ∨ m ≤ C₀.card ∨ m ≤ C₁.card := by omega
  rcases hchoose with h | h | h
  · obtain ⟨σ,hs⟩ := cut_repair p J M hMJ hM
    exact ⟨σ,h.trans (card_le_card hs)⟩
  · obtain ⟨σ,hs⟩ := cut_repair p J M₀ (hm0.trans hMJ) (pack_mono hM hm0)
    exact ⟨σ,h.trans (card_le_card hs)⟩
  · obtain ⟨σ,hs⟩ := cut_repair p J M₁ (hm1.trans hMJ) (pack_mono hM hm1)
    exact ⟨σ,h.trans (card_le_card hs)⟩

#print axioms two_thirds_repair
end Global580
