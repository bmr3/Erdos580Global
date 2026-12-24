import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic

/-! A finite set formulation of linear Hall repair. No computational
certificates are used. -/
namespace Global580
open Finset Function
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

variable {A I U K : Type*} [Fintype A] [Fintype U]

noncomputable def ends (f g : I → A) (i : I) : Finset A := {f i, g i}
noncomputable def support (f g : I → A) (M : Finset I) : Finset A :=
  M.biUnion (ends f g)

def Pack (f g : I → A) (M : Finset I) : Prop :=
  (∀ i ∈ M, f i ≠ g i) ∧
  (∀ i ∈ M, ∀ j ∈ M, i ≠ j → Disjoint (ends f g i) (ends f g j))

theorem mem_ends {f g : I → A} {i : I} {x : A} :
    x ∈ ends f g i ↔ x = f i ∨ x = g i := by
  simp [ends]

theorem mem_support {f g : I → A} {M : Finset I} {x : A} :
    x ∈ support f g M ↔ ∃ i ∈ M, x = f i ∨ x = g i := by
  simp [support, mem_ends]

theorem pack_mono {f g : I → A} {M N : Finset I} (h : Pack f g M) (hN : N ⊆ M) :
    Pack f g N := ⟨fun i hi => h.1 i (hN hi),
      fun i hi j hj hn => h.2 i (hN hi) j (hN hj) hn⟩

theorem support_card {f g : I → A} {M : Finset I} (h : Pack f g M) :
    (support f g M).card = 2 * M.card := by
  classical
  unfold support
  rw [card_biUnion]
  · calc
      (∑ i ∈ M, (ends f g i).card) = ∑ _i ∈ M, 2 := by
        apply sum_congr rfl
        intro i hi
        simp [ends, h.1 i hi]
      _ = _ := by simp [Nat.mul_comm]
  · intro i hi j hj hne
    exact h.2 i hi j hj hne

theorem exists_max_pack (f g : I → A) (E : Finset I) :
    ∃ M ⊆ E, Pack f g M ∧
      (∀ N ⊆ E, Pack f g N → N.card ≤ M.card) := by
  classical
  let S := E.powerset.filter (Pack f g)
  have hn : S.Nonempty := ⟨∅, by simp [S, Pack]⟩
  obtain ⟨M, hm, hmax⟩ := exists_max_image S Finset.card hn
  have hh := mem_filter.mp hm
  exact ⟨M, mem_powerset.mp hh.1, hh.2, fun N hN hP =>
    hmax N (mem_filter.mpr ⟨mem_powerset.mpr hN, hP⟩)⟩

theorem pack_cover {f g : I → A} {E M : Finset I} (hs : M ⊆ E)
    (hp : Pack f g M) (hm : ∀ N ⊆ E, Pack f g N → N.card ≤ M.card)
    {i : I} (hi : i ∈ E) (hne : f i ≠ g i) :
    f i ∈ support f g M ∨ g i ∈ support f g M := by
  classical
  by_contra! h
  have hn : i ∉ M := fun hh => h.1 (mem_support.mpr ⟨i, hh, Or.inl rfl⟩)
  have hd : ∀ j ∈ M, Disjoint (ends f g i) (ends f g j) := by
    intro j hj
    rw [disjoint_left]
    intro x hx hy
    rcases mem_ends.mp hx with rfl | rfl
    · exact h.1 (mem_support.mpr ⟨j, hj, mem_ends.mp hy⟩)
    · exact h.2 (mem_support.mpr ⟨j, hj, mem_ends.mp hy⟩)
  have pin : Pack f g (insert i M) := by
    constructor
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact hne
      · exact hp.1 j hj
    · intro j hj l hl hne'
      rcases mem_insert.mp hj with hji | hjM
      · subst j
        rcases mem_insert.mp hl with hli | hlM
        · subst l
          exact False.elim (hne' rfl)
        · exact hd l hlM
      · rcases mem_insert.mp hl with hli | hlM
        · subst l
          exact (hd j hjM).symm
        · exact hp.2 j hjM l hlM hne'
  have := hm _ (insert_subset hi hs) pin
  rw [card_insert_of_notMem hn] at this
  omega

theorem extend_pair_injection {B : Type*} (f g : B → A)
    (hf : Injective f) (hg : Injective g) :
    ∃ σ : Equiv.Perm A, ∀ i, σ (f i) = g i := by
  classical
  let e := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  refine ⟨e.extendSubtype, fun i => ?_⟩
  rw [e.extendSubtype_apply_of_mem _ ⟨i, rfl⟩]
  simp [e]

noncomputable def endpoint (f g : I → A) (M : Finset I) (i : M × Bool) : A :=
  if i.2 then f i.1 else g i.1

theorem endpoint_injective {f g : I → A} {M : Finset I} (hp : Pack f g M) :
    Injective (endpoint f g M) := by
  classical
  rintro ⟨⟨i, hi⟩, b⟩ ⟨⟨j, hj⟩, c⟩ heq
  have hh : i = j := by
    by_contra hne
    have hdi := disjoint_left.mp (hp.2 i hi j hj hne)
    have hm₁ : endpoint f g M (⟨i, hi⟩, b) ∈ ends f g i := by
      cases b <;> simp [endpoint, ends]
    have hm₂ : endpoint f g M (⟨i, hi⟩, b) ∈ ends f g j := by
      rw [heq]
      cases c <;> simp [endpoint, ends]
    exact hdi hm₁ hm₂
  subst j
  have hb : b = c := by
    cases b <;> cases c <;> simp_all [endpoint]
    · exact (hp.1 i hi heq.symm).elim
    · exact (hp.1 i hi heq).elim
  subst c
  rfl

theorem perm_match_packs {f g : I → A} {f' g' : K → A}
    {M : Finset I} {N : Finset K} (hM : Pack f g M) (hN : Pack f' g' N)
    (hc : M.card = N.card) :
    ∃ (σ : Equiv.Perm A) (e : M ≃ N),
      ∀ i : M, σ (f i) = f' (e i) ∧ σ (g i) = g' (e i) := by
  classical
  let e : M ≃ N := Fintype.equivOfCardEq (by simpa using hc)
  let h : M × Bool → A := fun i => endpoint f' g' N (e i.1, i.2)
  have hi : Injective h := (endpoint_injective hN).comp (Equiv.prodCongr e (Equiv.refl Bool)).injective
  obtain ⟨σ, hσ⟩ := extend_pair_injection (endpoint f g M) h (endpoint_injective hM) hi
  exact ⟨σ, e, fun i => ⟨by simpa [endpoint, h] using hσ (i, true),
    by simpa [endpoint, h] using hσ (i, false)⟩⟩

/-- Intersections are at least a-2d, even when the two chosen vertices coincide. -/
theorem pair_lower (C : A → Finset U) (k a d : ℕ)
    (hu : Fintype.card U + a ≤ 2*k) (hd : ∀ x, k ≤ (C x).card + d)
    (x y : A) : a ≤ (C x ∩ C y).card + 2*d := by
  have h := card_union_add_card_inter (C x) (C y)
  have h' := card_le_univ (s := C x ∪ C y)
  have hx := hd x
  have hy := hd y
  omega

/-- A Hall-deficient set of edges produces a large common list for both
ends of a length-two walk whose two edge lists are in the deficient union. -/
theorem distance_two_lower (C : A → Finset U) (k a d : ℕ)
    (hu : Fintype.card U + a ≤ 2*k) (hd : ∀ x, k ≤ (C x).card + d)
    (Z : Finset U) (x v y : A) (hx : C x ∩ C v ⊆ Z) (hy : C y ∩ C v ⊆ Z) :
    k + a ≤ (C x ∩ C y).card + 3*d + Z.card := by
  classical
  have hs : C x ∪ C y ⊆ (univ \ C v) ∪ Z := by
    intro z hz
    by_cases hzv : z ∈ C v
    · apply mem_union_right
      rcases mem_union.mp hz with h | h
      · exact hx (mem_inter.mpr ⟨h,hzv⟩)
      · exact hy (mem_inter.mpr ⟨h,hzv⟩)
    · exact mem_union_left _ (by simp [hzv])
  have hc := card_le_card hs
  have hb := card_union_le (univ \ C v) Z
  have hv := card_sdiff_of_subset (subset_univ (C v))
  have hv' := card_le_univ (s := C v)
  have ha := card_union_add_card_inter (C x) (C y)
  have h1 := hd x
  have h2 := hd v
  have h3 := hd y
  simp only [card_univ] at hv
  omega

theorem hall_on (E : Finset I) (D : I → Finset U)
    (h : ∀ J ⊆ E, J.card ≤ (J.biUnion D).card) :
    ∃ z : E → U, Injective z ∧ ∀ i : E, z i ∈ D i := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun i : E => D i)).mp
  intro J
  convert h (J.image Subtype.val) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact i.property) using 1
  · simp [card_image_of_injective _ Subtype.coe_injective]
  · rw [image_biUnion]

/-- A two-tier list family satisfies Hall if there are at most t short
lists, each of size at least t, and all other lists have size |E|. -/
theorem tiered_hall (E : Finset I) (D : I → Finset U) (t : ℕ)
    (hsmall : ∀ i ∈ E, t ≤ (D i).card)
    (hshort : (E.filter (fun i => (D i).card < E.card)).card ≤ t) :
    ∃ z : E → U, Injective z ∧ ∀ i : E, z i ∈ D i := by
  classical
  apply hall_on E D
  intro J hJ
  by_cases h : ∃ i ∈ J, E.card ≤ (D i).card
  · obtain ⟨i, hi, h⟩ := h
    exact (card_le_card hJ).trans (h.trans (card_le_card (subset_biUnion_of_mem D hi)))
  · push_neg at h
    have hsubset : J ⊆ E.filter (fun i => (D i).card < E.card) :=
      fun i hi => mem_filter.mpr ⟨hJ hi, h i hi⟩
    rcases J.eq_empty_or_nonempty with rfl | hJ'
    · simp
    · obtain ⟨i, hi⟩ := hJ'
      exact (card_le_card hsubset).trans (hshort.trans ((hsmall i (hJ hi)).trans
        (card_le_card (subset_biUnion_of_mem D hi))))


section Repair
variable (p : A → A) (E : Finset A)
def Adj (J : Finset A) (x y : A) : Prop :=
  (x ∈ J ∧ p x = y) ∨ (y ∈ J ∧ p y = x)

theorem adj_symm {J : Finset A} {x y : A} (h : Adj p J x y) :
    Adj p J y x := h.symm

def DistTwo (J : Finset A) (x y : A) : Prop :=
  x ≠ y ∧ ∃ v, Adj p J x v ∧ Adj p J y v

noncomputable def pairEdges (J : Finset A) : Finset (A × A) :=
  univ.filter fun q => DistTwo p J q.1 q.2

/-- Counting argument for the auxiliary distance-two packing. It uses
only the distinct child indices, nonloops and absence of reversed edges. -/
theorem distance_two_count (J D : Finset A)
    (hloop : ∀ x ∈ J, p x ≠ x)
    (hrev : ∀ x ∈ J, ∀ y ∈ J, p x = y → p y ≠ x)
    (hcover : ∀ x y, DistTwo p J x y → x ∈ D ∨ y ∈ D) :
    2*J.card ≤ Fintype.card A + 3*D.card := by
  classical
  have uniqueQ : ∀ (v x y : A), x ∉ D → y ∉ D →
      Adj p J x v → Adj p J y v → x = y := by
    intro v x y hx hy h1 h2
    by_contra hn
    exact (hcover x y ⟨hn, v, h1,h2⟩).elim hx hy
  let J₁ := J.filter (fun x => x ∈ D)
  let J₂ := J.filter (fun x => x ∉ D ∧ p x ∈ D)
  let J₃ := J.filter (fun x => x ∉ D ∧ p x ∉ D)
  have h1 : J₁.card ≤ D.card := card_le_card fun x hx => (mem_filter.mp hx).2
  have h2i : Set.InjOn p J₂ := by
    intro x hx y hy he
    have hx' := mem_filter.mp (show x ∈ J₂ from hx)
    have hy' := mem_filter.mp (show y ∈ J₂ from hy)
    exact uniqueQ (p y) x y hx'.2.1 hy'.2.1
      (Or.inl ⟨hx'.1,he⟩) (Or.inl ⟨hy'.1,rfl⟩)
  have h2s : J₂.image p ⊆ D := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hx).2.2
  have h2 := card_le_card h2s
  rw [card_image_of_injOn h2i] at h2
  have h3i : Set.InjOn p J₃ := by
    intro x hx y hy he
    have hx' := mem_filter.mp (show x ∈ J₃ from hx)
    have hy' := mem_filter.mp (show y ∈ J₃ from hy)
    exact uniqueQ (p y) x y hx'.2.1 hy'.2.1
      (Or.inl ⟨hx'.1,he⟩) (Or.inl ⟨hy'.1,rfl⟩)
  have h3d : Disjoint J₃ (J₃.image p) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨y,hy,he⟩ := mem_image.mp hy
    have hx' := mem_filter.mp hx
    have hy' := mem_filter.mp hy
    have eq := uniqueQ x (p x) y hx'.2.2 hy'.2.1
      (Or.inr ⟨hx'.1,rfl⟩) (Or.inl ⟨hy'.1,he⟩)
    exact (hrev y hy'.1 x hx'.1 he) eq
  have h3s : J₃ ∪ J₃.image p ⊆ univ \ D := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · simp [(mem_filter.mp hx).2.1]
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      simp [(mem_filter.mp hy).2.2]
  have h3 := card_le_card h3s
  rw [card_union_of_disjoint h3d, card_image_of_injOn h3i,
    card_sdiff_of_subset (subset_univ D), card_univ] at h3
  have hD := card_le_univ (s := D)
  have hsub : J ⊆ J₁ ∪ J₂ ∪ J₃ := by
    intro x hx
    by_cases hxD : x ∈ D
    · simp [J₁,J₂,J₃,hx,hxD]
    · by_cases hpD : p x ∈ D <;> simp [J₁,J₂,J₃,hx,hxD,hpD]
  have hJ := card_le_card hsub
  have h4 := card_union_le (J₁ ∪ J₂) J₃
  have h5 := card_union_le J₁ J₂
  omega

theorem distance_two_matching (J : Finset A) (m : ℕ)
    (hloop : ∀ x ∈ J, p x ≠ x)
    (hrev : ∀ x ∈ J, ∀ y ∈ J, p x = y → p y ≠ x)
    (hlarge : 8*m ≤ Fintype.card A)
    (hJ : Fintype.card A ≤ J.card + m) :
    ∃ N ⊆ pairEdges p J, Pack Prod.fst Prod.snd N ∧ N.card = m := by
  classical
  obtain ⟨N,hN,hpack,hmax⟩ :=
    exists_max_pack (Prod.fst : A × A → A) Prod.snd (pairEdges p J)
  have hc : ∀ x y, DistTwo p J x y →
      x ∈ support Prod.fst Prod.snd N ∨ y ∈ support Prod.fst Prod.snd N := by
    intro x y h
    have hm : (x,y) ∈ pairEdges p J := by simp [pairEdges,h]
    exact pack_cover hN hpack hmax hm h.1
  have hcount := distance_two_count p J _ hloop hrev hc
  rw [support_card hpack] at hcount
  have hcard : m ≤ N.card := by omega
  obtain ⟨N',hN',heq⟩ := exists_subset_card_eq hcard
  exact ⟨N',hN'.trans hN,pack_mono hpack hN',heq⟩

/-- The star branch: a small vertex cover of the original edge family
forces a permutation reinforcing many edges of a large deficient subfamily. -/
theorem star_repair (J D : Finset A) (m : ℕ)
    (hJE : J ⊆ E)
    (hcover : ∀ i ∈ J, i ∈ D ∨ p i ∈ D)
    (hlarge : 8*m ≤ Fintype.card A)
    (hJ : Fintype.card A ≤ J.card + m)
    (hsmall : D.card ≤ 2*m)
    (hpos : 0 < m) :
    ∃ σ : Equiv.Perm A, m ≤ (E.filter (fun i =>
      DistTwo p J (σ i) (σ (p i)))).card := by
  classical
  let L : Finset A := univ.filter (fun x => x ∉ D ∧ ∃ v ∈ D, Adj p J x v)
  have hJsub : J ⊆ D ∪ L := by
    intro x hx
    rcases hcover x hx with h | h
    · exact mem_union_left _ h
    · by_cases hxD : x ∈ D
      · exact mem_union_left _ hxD
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hxD, p x, h, Or.inl ⟨hx,rfl⟩⟩)
  have hlower := card_le_card hJsub
  have hlower' := card_union_le D L
  have hmL : ∀ x : L, ∃ v ∈ D, Adj p J x v :=
    fun x => (mem_filter.mp x.property).2.2
  choose c hcD hcAdj using hmL
  let Z : Finset A := univ.image (c : L → A)
  have hZD : Z ⊆ D := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hcD i
  have hrep : ∀ z : Z, ∃ x : L, c x = z := by
    intro z
    obtain ⟨x,_,hx⟩ := mem_image.mp z.property
    exact ⟨x,hx⟩
  choose rep hrep using hrep
  let Y : Finset A := univ.image (fun z : Z => (rep z).val)
  have hY : Y ⊆ L := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact (rep z).property
  have hYdis : Disjoint Y Z := by
    rw [disjoint_left]
    intro x hx hz
    exact (mem_filter.mp (hY hx)).2.1 (hZD hz)
  have hYcard : Y.card ≤ D.card := by
    calc
      Y.card ≤ (univ : Finset Z).card := card_image_le
      _ = Z.card := by simp
      _ ≤ D.card := card_le_card hZD
  let L' := L \ Y
  let B := Z ∪ L'
  have hL'D : Disjoint L' D := by
    rw [disjoint_left]
    intro x hx hd
    exact (mem_filter.mp (mem_sdiff.mp hx).1).2.1 hd
  let f : B → A := fun x => x.val
  let g : B → A := fun x => if hz : x.val ∈ Z then (rep ⟨x.val,hz⟩).val else x.val
  have hf : Injective f := Subtype.val_injective
  have hg : Injective g := by
    intro x y h
    apply Subtype.ext
    by_cases hx : x.val ∈ Z <;> by_cases hy : y.val ∈ Z
    · have h' : rep ⟨x.val,hx⟩ = rep ⟨y.val,hy⟩ := by
        apply Subtype.ext
        simpa [g,hx,hy] using h
      have := congrArg c h'
      simpa [hrep] using this
    · have h' : y.val ∈ Y := by
        have hxy : (rep ⟨x.val,hx⟩).val = y.val := by simpa [g,hx,hy] using h
        exact mem_image.mpr ⟨⟨x.val,hx⟩,mem_univ _,hxy⟩
      have hy' : y.val ∈ L' := (mem_union.mp y.property).resolve_left hy
      exact False.elim ((mem_sdiff.mp hy').2 h')
    · have h' : x.val ∈ Y := by
        have hxy : (rep ⟨y.val,hy⟩).val = x.val := by simpa [g,hx,hy] using h.symm
        exact mem_image.mpr ⟨⟨y.val,hy⟩,mem_univ _,hxy⟩
      have hx' : x.val ∈ L' := (mem_union.mp x.property).resolve_left hx
      exact False.elim ((mem_sdiff.mp hx').2 h')
    · simpa [g,hx,hy] using h
  obtain ⟨σ,hσ⟩ := extend_pair_injection f g hf hg
  have hZmove : ∀ z : Z, σ z.val = (rep z).val := by
    intro z
    simpa [f,g,z.property] using hσ (⟨z.val,mem_union_left _ z.property⟩ : B)
  have hLfix : ∀ x ∈ L', σ x = x := by
    intro x hx
    have hn : x ∉ Z := fun h => (disjoint_left.mp hL'D hx) (hZD h)
    simpa [f,g,hn] using hσ (⟨x,mem_union_right _ hx⟩ : B)
  let c' : L' → A := fun x => c ⟨x.val,(mem_sdiff.mp x.property).1⟩
  have hc' : ∀ x : L', c' x ∈ Z := by
    intro x
    exact mem_image.mpr ⟨⟨x.val,(mem_sdiff.mp x.property).1⟩,mem_univ _,rfl⟩
  have hadj' : ∀ x : L', Adj p J x.val (c' x) := fun x =>
    hcAdj ⟨x.val,(mem_sdiff.mp x.property).1⟩
  let edge : L' → A := fun x =>
    if x.val ∈ J ∧ p x.val = c' x then x.val else c' x
  have he : ∀ x : L', edge x ∈ J ∧
      ((edge x = x.val ∧ p (edge x) = c' x) ∨
       (edge x = c' x ∧ p (edge x) = x.val)) := by
    intro x
    rcases hadj' x with h | h
    · simp [edge,h,h.1,h.2]
    · by_cases h' : x.val ∈ J ∧ p x.val = c' x
      · simp [edge,h',h'.1,h'.2]
      · simp [edge,h',h.1,h.2]
  have hinj : Injective edge := by
    intro x y hh
    apply Subtype.ext
    have hxnot : x.val ∉ D := (mem_filter.mp (mem_sdiff.mp x.property).1).2.1
    have hynot : y.val ∉ D := (mem_filter.mp (mem_sdiff.mp y.property).1).2.1
    have hcx := hZD (hc' x)
    have hcy := hZD (hc' y)
    rcases (he x).2 with hx | hx <;> rcases (he y).2 with hy | hy
    · exact hx.1.symm.trans (hh.trans hy.1)
    · exact False.elim (hxnot (by rw [←hx.1,hh,hy.1]; exact hcy))
    · exact False.elim (hynot (by rw [←hy.1,←hh,hx.1]; exact hcx))
    · exact hx.2.symm.trans ((congrArg p hh).trans hy.2)
  have hgood : ∀ x : L', DistTwo p J (σ x.val) (σ (c' x)) := by
    intro x
    have hz := hc' x
    have hmov := hZmove ⟨c' x,hz⟩
    have hfix := hLfix x.val x.property
    rw [hfix,hmov]
    have hn : x.val ≠ (rep ⟨c' x,hz⟩).val := by
      intro heq
      exact (mem_sdiff.mp x.property).2
        (mem_image.mpr ⟨⟨c' x,hz⟩,mem_univ _,heq.symm⟩)
    refine ⟨hn,c' x,hadj' x,?_⟩
    have h := hcAdj (rep ⟨c' x,hz⟩)
    rw [hrep] at h
    exact h
  let Q := E.filter (fun i => DistTwo p J (σ i) (σ (p i)))
  let qe : L' → Q := fun x => ⟨edge x, by
    refine mem_filter.mpr ⟨hJE (he x).1,?_⟩
    rcases (he x).2 with h | h
    · rw [h.2,h.1]; exact hgood x
    · rw [h.2,h.1]
      obtain ⟨hn,v,h1,h2⟩ := hgood x
      exact ⟨hn.symm,v,h2,h1⟩⟩
  have hcard := Fintype.card_le_of_injective qe (fun _ _ h => hinj (congrArg Subtype.val h))
  simp only [Fintype.card_coe] at hcard
  have hL' := card_sdiff_of_subset hY
  change L'.card = L.card - Y.card at hL'
  have hYL := card_le_card hY
  refine ⟨σ, ?_⟩
  change m ≤ Q.card
  omega


/-- Abstract IP, valid even for directed parent systems which have
cycles of length at least three. The edge index set has size a-1;
each edge has a distinct child and reversed duplicates are excluded. -/
theorem linear_repair (C : A → Finset U) (p : A → A) (r : A)
    (k d : ℕ)
    (hu : Fintype.card U + Fintype.card A ≤ 2*k)
    (hk : 2*Fintype.card A ≤ k+1)
    (hs : 16*d ≤ Fintype.card A + 8)
    (hd : ∀ x, k ≤ (C x).card + d)
    (hloop : ∀ x ≠ r, p x ≠ x)
    (hrev : ∀ x ≠ r, ∀ y ≠ r, p x = y → p y ≠ x) :
    ∃ (σ : Equiv.Perm A) (z : ↥(univ.erase r : Finset A) → U),
      Injective z ∧ ∀ i : ↥(univ.erase r : Finset A),
        z i ∈ C (σ i) ∩ C (σ (p i)) := by
  classical
  let a := Fintype.card A
  let E : Finset A := univ.erase r
  have hE : E.card + 1 = a := by
    have hp : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨r⟩
    simp [E, a, card_erase_of_mem (mem_univ r)]
    omega
  let base : A → Finset U := fun i => C i ∩ C (p i)
  by_cases hall : ∀ J ⊆ E, J.card ≤ (J.biUnion base).card
  · obtain ⟨z,hz,hmem⟩ := hall_on E base hall
    exact ⟨Equiv.refl _, z,hz,hmem⟩
  push_neg at hall
  obtain ⟨J,hJE,hJbad⟩ := hall
  let Z := J.biUnion base
  have hZ : Z.card < J.card := hJbad
  have hJne : J.Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨i,hi⟩ := hJne
  have hbase : (base i).card ≤ Z.card :=
    card_le_card (subset_biUnion_of_mem base hi)
  have hpair := pair_lower C k a d hu hd i (p i)
  have hJle := card_le_card hJE
  have hdpos : 0 < d := by
    change a ≤ (base i).card + 2*d at hpair
    omega
  let m := 2*d-1
  have hm : m+1 = 2*d := by omega
  have hmpos : 0 < m := by omega
  have hbig : 8*m ≤ a := by change 16*d ≤ a+8 at hs; omega
  have hjbig : a ≤ J.card + m := by
    change a ≤ (base i).card + 2*d at hpair
    omega
  have hloopE : ∀ x ∈ E, p x ≠ x := fun x hx =>
    hloop x (ne_of_mem_erase hx)
  have hrevJ : ∀ x ∈ J, ∀ y ∈ J, p x = y → p y ≠ x := fun x hx y hy =>
    hrev x (ne_of_mem_erase (hJE hx)) y (ne_of_mem_erase (hJE hy))
  have hstrong : ∀ x y, DistTwo p J x y → E.card ≤ (C x ∩ C y).card := by
    intro x y h
    obtain ⟨_,v,hx,hy⟩ := h
    have aux : ∀ w, Adj p J w v → C w ∩ C v ⊆ Z := by
      intro w hw
      rcases hw with ⟨hw,hp⟩ | ⟨hw,hp⟩
      · have h := subset_biUnion_of_mem base hw
        simpa [base,hp] using h
      · have h := subset_biUnion_of_mem base hw
        simpa [base,hp,inter_comm] using h
    have hh := distance_two_lower C k a d hu hd Z x v y (aux x hx) (aux y hy)
    change 2*a ≤ k+1 at hk
    omega
  have hreinf : ∃ σ : Equiv.Perm A, m ≤
      (E.filter (fun i => DistTwo p J (σ i) (σ (p i)))).card := by
    obtain ⟨M,hM,hPack,hmax⟩ := exists_max_pack (id : A → A) p E
    by_cases hmM : m ≤ M.card
    · obtain ⟨M',hM',hm'⟩ := exists_subset_card_eq hmM
      obtain ⟨N,hN,hNpack,hNcard⟩ :=
        distance_two_matching p J m (fun x hx => hloopE x (hJE hx)) hrevJ hbig hjbig
      obtain ⟨σ,e,hσ⟩ := perm_match_packs (pack_mono hPack hM') hNpack (hm'.trans hNcard.symm)
      refine ⟨σ,?_⟩
      have hsub : M' ⊆ E.filter (fun i => DistTwo p J (σ i) (σ (p i))) := by
        intro x hx
        have h := hσ ⟨x,hx⟩
        refine mem_filter.mpr ⟨hM (hM' hx),?_⟩
        have he : ((e ⟨x,hx⟩) : A × A) ∈ pairEdges p J := hN (e ⟨x,hx⟩).property
        have he' := (mem_filter.mp he).2
        simp only [id_eq, Subtype.coe_mk] at h
        rw [h.1,h.2]
        exact he'
      exact hm'.symm.le.trans (card_le_card hsub)
    · let D := support (id : A → A) p M
      have hcover : ∀ i ∈ J, i ∈ D ∨ p i ∈ D := by
        intro i hi
        exact pack_cover hM hPack hmax (hJE hi) (Ne.symm (hloopE i (hJE hi)))
      have hD : D.card ≤ 2*m := by
        rw [show D.card = 2*M.card from support_card hPack]
        omega
      exact star_repair p E J D m hJE hcover hbig hjbig hD hmpos
  obtain ⟨σ,hσ⟩ := hreinf
  let lists : A → Finset U := fun i => C (σ i) ∩ C (σ (p i))
  have htier : (E.filter (fun i => (lists i).card < E.card)).card ≤ a-2*d := by
    have hsub : (E.filter (fun i => DistTwo p J (σ i) (σ (p i)))) ⊆
        E.filter (fun i => ¬ (lists i).card < E.card) := by
      intro i hi
      have h := mem_filter.mp hi
      exact mem_filter.mpr ⟨h.1,not_lt_of_ge (hstrong _ _ h.2)⟩
    have hcnt := card_le_card hsub
    have hsum := card_filter_add_card_filter_not (s := E)
      (p := fun i => (lists i).card < E.card)
    omega
  have hsmall : ∀ i ∈ E, a-2*d ≤ (lists i).card := by
    intro i _
    have := pair_lower C k a d hu hd (σ i) (σ (p i))
    change a ≤ (lists i).card + 2*d at this
    omega
  obtain ⟨z,hz,hmem⟩ := tiered_hall E lists (a-2*d) hsmall htier
  exact ⟨σ,z,hz,hmem⟩

end Repair

section Graph
variable {V : Type*} [Fintype V]
open SimpleGraph

/-- One new vertex for every edge; no inducedness is requested. -/
def simpleSubdivision (R : SimpleGraph A) : SimpleGraph (A ⊕ R.edgeSet) where
  Adj u v := match u,v with
    | Sum.inl x, Sum.inr e => x ∈ e.val
    | Sum.inr e, Sum.inl x => x ∈ e.val
    | _, _ => False
  symm := by intro x y h; cases x <;> cases y <;> exact h
  loopless := ⟨by intro x; cases x <;> exact id⟩

theorem parent_exists (R : SimpleGraph A) (hR : R.IsTree) (r : A) :
    ∃ p : A → A, ∀ x ≠ r, R.Adj x (p x) ∧
      R.dist (p x) r + 1 = R.dist x r := by
  classical
  have h : ∀ x : A, ∃ y : A, x ≠ r →
      R.Adj x y ∧ R.dist y r + 1 = R.dist x r := by
    intro x
    by_cases hx : x = r
    · exact ⟨r,fun hn => (hn hx).elim⟩
    obtain ⟨w,hw⟩ := hR.isConnected.exists_walk_length_eq_dist x r
    cases w with
    | nil => exact (hx rfl).elim
    | cons hadj w =>
      rename_i v
      refine ⟨_,fun _ => ⟨hadj,?_⟩⟩
      have hle := R.dist_le w
      have htri := hR.isConnected.dist_triangle (u := x) (v := v) (w := r)
      have h1 := dist_eq_one_iff_adj.mpr hadj
      simp only [Walk.length_cons] at hw
      omega
  choose p hp using h
  exact ⟨p,hp⟩

theorem subdivision_from_external_degree (G : SimpleGraph V) (R : SimpleGraph A)
    (X : Finset V) (hR : R.IsTree) (k d : ℕ)
    (hn : Fintype.card V ≤ 2*k)
    (ha : X.card = Fintype.card A)
    (hk : 2*X.card ≤ k+1)
    (hs : 16*d ≤ X.card+8)
    (hd : ∀ x ∈ X, k ≤ (G.neighborFinset x \ X).card+d) :
    ∃ f : (simpleSubdivision R).Copy G,
      (∀ x : A, f (Sum.inl x) ∈ X) ∧
      (∀ x ∈ X, ∃ i : A, f (Sum.inl i) = x) ∧
      (∀ e : R.edgeSet, f (Sum.inr e) ∉ X) := by
  classical
  let U := {v : V // v ∉ X}
  let e : A ≃ X := Fintype.equivOfCardEq (by simpa using ha.symm)
  let C : A → Finset U := fun x => univ.filter (fun u : U => G.Adj (e x).val u.val)
  have hu : Fintype.card U + Fintype.card A ≤ 2*k := by
    have h := Fintype.card_subtype_compl (fun v : V => v ∈ X)
    simp only [Fintype.card_coe] at h
    have hle := card_le_univ (s := X)
    change Fintype.card U = Fintype.card V - X.card at h
    omega
  have hC : ∀ x, k ≤ (C x).card+d := by
    intro x
    have hcard : (C x).card = (G.neighborFinset (e x).val \ X).card := by
      have hh : (C x).image Subtype.val = G.neighborFinset (e x).val \ X := by
        ext y
        constructor
        · intro hy
          obtain ⟨u,hU,rfl⟩ := mem_image.mp hy
          exact mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr (mem_filter.mp hU).2,u.property⟩
        · intro hy
          have h := mem_sdiff.mp hy
          exact mem_image.mpr ⟨⟨y,h.2⟩,mem_filter.mpr ⟨mem_univ _,(mem_neighborFinset _ _ _).mp h.1⟩,rfl⟩
      rw [←hh,card_image_of_injective _ Subtype.coe_injective]
    rw [hcard]
    exact hd _ (e x).property
  let r : A := hR.isConnected.nonempty.some
  obtain ⟨p,hp⟩ := parent_exists R hR r
  have hloop : ∀ x ≠ r, p x ≠ x := by
    intro x hx
    exact (hp x hx).1.ne.symm
  have hrev : ∀ x ≠ r, ∀ y ≠ r, p x = y → p y ≠ x := by
    intro x hx y hy he he'
    have h1 := (hp x hx).2
    have h2 := (hp y hy).2
    rw [he] at h1
    rw [he'] at h2
    omega
  obtain ⟨σ,z,hzinj,hz⟩ := linear_repair C p r k d hu
    (by simpa [← ha] using hk) (by simpa [← ha] using hs) hC hloop hrev
  let E := (univ.erase r : Finset A)
  let edge : E → R.edgeSet := fun i =>
    ⟨s(i.val,p i.val), (hp i.val (ne_of_mem_erase i.property)).1⟩
  have hedge : Injective edge := by
    intro i j h
    apply Subtype.ext
    have hh := Sym2.eq_iff.mp (congrArg Subtype.val h)
    rcases hh with h | h
    · exact h.1
    · exact False.elim (hrev i.val (ne_of_mem_erase i.property)
        j.val (ne_of_mem_erase j.property) h.2 h.1.symm)
  have hcard : Fintype.card E = Fintype.card R.edgeSet := by
    have h := hR.card_edgeFinset
    rw [←card_edgeSet] at h
    simp only [Fintype.card_coe,E,card_erase_of_mem (mem_univ r),card_univ]
    omega
  let ee : E ≃ R.edgeSet := Equiv.ofBijective edge
    ((Fintype.bijective_iff_injective_and_card edge).mpr ⟨hedge,hcard⟩)
  let f : A ⊕ R.edgeSet → V := Sum.elim (fun x => (e (σ x)).val)
    (fun ed => (z (ee.symm ed)).val)
  have hfinj : Injective f := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        exact congrArg Sum.inl (σ.injective (e.injective (Subtype.ext h)))
      | inr y =>
        exact False.elim ((z (ee.symm y)).property (by change f (Sum.inr y) ∈ X; rw [←h]; exact (e (σ x)).property))
    | inr x =>
      cases y with
      | inl y =>
        exact False.elim ((z (ee.symm x)).property (by change f (Sum.inr x) ∈ X; rw [h]; exact (e (σ y)).property))
      | inr y =>
        exact congrArg Sum.inr (ee.symm.injective (hzinj (Subtype.ext h)))
  have hfadj : ∀ (x : A) (ed : R.edgeSet), x ∈ ed.val →
      G.Adj (e (σ x)).val (z (ee.symm ed)).val := by
    intro x ed hx
    let i := ee.symm ed
    have hei : ee i = ed := ee.apply_symm_apply ed
    have he' : s(i.val,p i.val) = ed.val := congrArg Subtype.val hei
    rw [←he', Sym2.mem_iff] at hx
    have hh := hz i
    simp only [mem_inter] at hh
    rcases hx with hx | hx
    · rw [hx]; exact (mem_filter.mp hh.1).2
    · rw [hx]; exact (mem_filter.mp hh.2).2
  let copy : (simpleSubdivision R).Copy G :=
    ⟨⟨f,by
      intro x y h
      cases x with
      | inl x =>
        cases y with
        | inl y => exact False.elim h
        | inr y => exact hfadj x y h
      | inr x =>
        cases y with
        | inl y => exact (hfadj y x h).symm
        | inr y => exact False.elim h⟩,hfinj⟩
  refine ⟨copy,fun x => (e (σ x)).property,?_,fun ed => (z (ee.symm ed)).property⟩
  intro x hx
  refine ⟨σ.symm (e.symm ⟨x,hx⟩),?_⟩
  change (e (σ (σ.symm (e.symm ⟨x,hx⟩)))).val = x
  simp

/-- Literal graph-theoretic form of IP: all original vertices are placed
exactly in the specified high-degree set. -/
theorem subdivision_high_degree (G : SimpleGraph V) (R : SimpleGraph A)
    (X : Finset V) (hR : R.IsTree) (k d : ℕ)
    (hn : Fintype.card V ≤ 2*k)
    (ha : X.card = Fintype.card A)
    (hk : 2*X.card ≤ k+1)
    (hs : 16*d ≤ X.card+8)
    (hdegree : ∀ x ∈ X, k ≤ G.degree x)
    (hinternal : ∀ x ∈ X, (G.neighborFinset x ∩ X).card ≤ d) :
    ∃ f : (simpleSubdivision R).Copy G,
      (∀ x : A, f (Sum.inl x) ∈ X) ∧
      (∀ x ∈ X, ∃ i : A, f (Sum.inl i) = x) ∧
      (∀ e : R.edgeSet, f (Sum.inr e) ∉ X) := by
  classical
  apply subdivision_from_external_degree G R X hR k d hn ha hk hs
  intro x hx
  have h := card_sdiff_add_card_inter (G.neighborFinset x) X
  have hdeg := hdegree x hx
  have hint := hinternal x hx
  rw [G.card_neighborFinset_eq_degree] at h
  omega

end Graph
end Global580
#print axioms Global580.linear_repair
#print axioms Global580.subdivision_high_degree
