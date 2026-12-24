import Global580CutRepair
import Mathlib.Data.Finset.Sum

namespace Global580
open Finset Function
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {A L U H : Type*} [Fintype A] [Fintype L] [Fintype U] [Fintype H]

/-- Mixed Hall: enough full-size pair lists, with a separate floor for triples. -/
theorem mixed_hall (E : Finset A) (P : A → Finset U) (T : H → Finset U)
    (b w h m : ℕ)
    (hb : E.card + Fintype.card H = b) (hh : Fintype.card H = h)
    (hwm : b ≤ w+m)
    (hp : ∀ i ∈ E, w ≤ (P i).card)
    (ht : ∀ j, h ≤ (T j).card)
    (hm : m ≤ (E.filter (fun i => b ≤ (P i).card)).card) :
    ∀ J ⊆ E.disjSum (univ : Finset H), J.card ≤ (J.biUnion (Sum.elim P T)).card := by
  classical
  intro J hJ
  have hJL : J.toLeft ⊆ E := (subset_disjSum.mp hJ).1
  have hJR := card_le_univ (s := J.toRight)
  have hsum := card_toLeft_add_card_toRight (u := J)
  have hJb := card_le_card hJ
  rw [card_disjSum, card_univ, hb] at hJb
  by_cases hS : ∃ i ∈ J.toLeft, b ≤ (P i).card
  · obtain ⟨i,hi,h⟩ := hS
    exact hJb.trans (h.trans (card_le_card (subset_biUnion_of_mem (Sum.elim P T) (mem_toLeft.mp hi))))
  push_neg at hS
  have hweak : J.toLeft ⊆ E.filter (fun i => ¬ b ≤ (P i).card) :=
    fun i hi => mem_filter.mpr ⟨hJL hi,not_le_of_gt (hS i hi)⟩
  have hwc := card_le_card hweak
  have hpart := card_filter_add_card_filter_not (s := E) (p := fun i => b ≤ (P i).card)
  rcases J.toLeft.eq_empty_or_nonempty with hzero | hn
  · have h0 : J.toLeft.card = 0 := by simp [hzero]
    rcases J.toRight.eq_empty_or_nonempty with hz | hh'
    · have h1 : J.toRight.card = 0 := by simp [hz]
      omega
    · obtain ⟨j,hj⟩ := hh'
      have hsub := card_le_card (subset_biUnion_of_mem (Sum.elim P T) (mem_toRight.mp hj))
      have hmin := ht j
      change (T j).card ≤ _ at hsub
      omega
  · obtain ⟨i,hi⟩ := hn
    have hsub := card_le_card (subset_biUnion_of_mem (Sum.elim P T) (mem_toLeft.mp hi))
    have hmin := hp i (hJL hi)
    change (P i).card ≤ _ at hsub
    omega

noncomputable def pairLists (C : L → Finset U) (f : A → L) (p : A → A) (i : A) :=
  C (f i) ∩ C (f (p i))

noncomputable def tripleLists (C : L → Finset U) (f : A → L) (t₁ t₂ t₃ : H → A) (j : H) :=
  (C (f (t₁ j)) ∩ C (f (t₂ j))) ∩ C (f (t₃ j))

theorem triple_lower (C : L → Finset U) (k d h : ℕ)
    (hu : Fintype.card U = k) (hd : ∀ x, k ≤ (C x).card+d)
    (hh : 3*d+h ≤ k) (x y z : L) :
    h ≤ ((C x ∩ C y) ∩ C z).card := by
  have h1 := pair_lower C k k d (by omega) hd x y
  have h2 := card_union_add_card_inter (C x ∩ C y) (C z)
  have h3 := card_le_univ (s := (C x ∩ C y) ∪ C z)
  have h4 := hd z
  omega

/-- Extract a forest of deficient pairs. Every distance-two pair in this
forest then has a full common list. -/
theorem mixed_deficit (C : L → Finset U) (f : A → L) (p : A → A)
    (t₁ t₂ t₃ : H → A) (E : Finset A) (k d b h w : ℕ)
    (hu : Fintype.card U = k) (hd : ∀ x, k ≤ (C x).card+d)
    (hh : Fintype.card H = h) (hb : E.card+h=b)
    (h3 : 3*d+h ≤ k) (h2 : 2*b ≤ k) (hw : w=k-2*d)
    (hbad : ¬ ∀ J ⊆ E.disjSum (univ : Finset H),
      J.card ≤ (J.biUnion (Sum.elim (pairLists C f p) (tripleLists C f t₁ t₂ t₃))).card) :
    ∃ J ⊆ E, w+1 ≤ J.card+h ∧
      ∀ x y, DistTwo p J x y → b ≤ (C (f x) ∩ C (f y)).card := by
  classical
  push_neg at hbad
  obtain ⟨K,hK,hbad⟩ := hbad
  let J := K.toLeft
  let D := Sum.elim (pairLists C f p) (tripleLists C f t₁ t₂ t₃)
  let Z := K.biUnion D
  have hJE : J ⊆ E := (subset_disjSum.mp hK).1
  have hsum : J.card + K.toRight.card = K.card := card_toLeft_add_card_toRight
  have hR := card_le_univ (s := K.toRight)
  have hKb := card_le_card hK
  rw [card_disjSum,card_univ,hh,hb] at hKb
  have hZ : Z.card < K.card := hbad
  have hnon : J.Nonempty := by
    rw [←card_pos]
    by_contra! hz
    rcases K.toRight.eq_empty_or_nonempty with he | he
    · have hz' : K.toRight.card = 0 := by simp [he]
      omega
    · obtain ⟨j,hj⟩ := he
      have hsub : (tripleLists C f t₁ t₂ t₃ j).card ≤ Z.card :=
        card_le_card (subset_biUnion_of_mem D (mem_toRight.mp hj))
      have hmin := triple_lower C k d h hu hd h3 (f (t₁ j)) (f (t₂ j)) (f (t₃ j))
      change h ≤ (tripleLists C f t₁ t₂ t₃ j).card at hmin
      omega
  obtain ⟨i,hi⟩ := hnon
  have hsub : (pairLists C f p i).card ≤ Z.card :=
    card_le_card (subset_biUnion_of_mem D (mem_toLeft.mp hi))
  have hmin := pair_lower C k k d (by omega) hd (f i) (f (p i))
  change k ≤ (pairLists C f p i).card + 2*d at hmin
  refine ⟨J,hJE,by omega,?_⟩
  intro x y hxy
  obtain ⟨_,v,hx,hy⟩ := hxy
  have aux : ∀ q, Adj p J q v → C (f q) ∩ C (f v) ⊆ Z := by
    intro q hq
    rcases hq with ⟨hq,he⟩ | ⟨hq,he⟩
    · have hs := subset_biUnion_of_mem D (mem_toLeft.mp hq)
      simpa [D,pairLists,he] using hs
    · have hs := subset_biUnion_of_mem D (mem_toLeft.mp hq)
      simpa [D,pairLists,he,inter_comm] using hs
  have hr := distance_two_lower C k k d (by omega) hd Z (f x) (f v) (f y) (aux x hx) (aux y hy)
  omega

/-- Core new result: no restriction on the maximum matching of the target forest. -/
theorem mixed_repair_criterion (C : L → Finset U) (p : A → A)
    (t₁ t₂ t₃ : H → A) (E : Finset A) (rank : A → ℕ) (k d b h : ℕ)
    (hl : Fintype.card L = k) (hu : Fintype.card U = k)
    (ha : Fintype.card A = b+h+1) (hh : Fintype.card H = h)
    (hb : E.card+h=b) (hab : Fintype.card A+b ≤ k)
    (h3 : 3*d+h ≤ k)
    (hrepair : ∀ M ⊆ E, Pack (id : A → A) p M →
      (∀ N ⊆ E, Pack (id : A → A) p N → N.card ≤ M.card) →
      M.card < b-(k-2*d) →
      3*(b-(k-2*d))+2*M.card+2*h ≤ 2*(k-2*d+1))
    (hd : ∀ x, k ≤ (C x).card+d)
    (hlt : ∀ i ∈ E, rank (p i) < rank i) :
    ∃ (f : A ↪ L) (z : (E.disjSum (univ : Finset H)) → U),
      Injective z ∧ ∀ i : ↥(E.disjSum (univ : Finset H)), z i ∈ Sum.elim (pairLists C f p) (tripleLists C f t₁ t₂ t₃) i := by
  classical
  let a := Fintype.card A
  let w := k-2*d
  let m := b-w
  have hwm : b ≤ w+m := by omega
  have h2 : 2*b ≤ k := by omega
  have hw : w+2*d=k := by omega
  let f₀ : A ↪ L := (Function.Embedding.nonempty_of_card_le (by omega : Fintype.card A ≤ Fintype.card L)).some
  have finish : ∀ f : A ↪ L, m ≤ (E.filter (fun i => b ≤ (pairLists C f p i).card)).card →
    ∃ z : (E.disjSum (univ : Finset H)) → U,
      Injective z ∧ ∀ i : ↥(E.disjSum (univ : Finset H)), z i ∈ Sum.elim (pairLists C f p) (tripleLists C f t₁ t₂ t₃) i := by
    intro f hM
    apply hall_on
    apply mixed_hall E (pairLists C f p) (tripleLists C f t₁ t₂ t₃) b w h m (by omega) hh hwm ?_ ?_ hM
    · intro i _
      have hp := pair_lower C k k d (by omega) hd (f i) (f (p i))
      change k ≤ (pairLists C f p i).card + 2*d at hp
      omega
    · intro j
      exact triple_lower C k d h hu hd h3 _ _ _
  by_cases hm : m=0
  · obtain ⟨z,hz,hmem⟩ := finish f₀ (by omega)
    exact ⟨f₀,z,hz,hmem⟩
  have hmpos : 0 < m := by omega
  have hbm : b = w+m := by omega
  have h2m : 2*m ≤ b := by omega
  have hjlarge : 2*(w+1) > Fintype.card A+2*h := by
    by_cases hcase : 7*d ≤ 2*k <;> omega
  let Q := (univ : Finset (L × L)).filter (fun q => q.1 ≠ q.2 ∧ b ≤ (C q.1 ∩ C q.2).card)
  obtain ⟨M,hME,hM,hmax⟩ := exists_max_pack (id : A → A) p E
  by_cases hbig : m ≤ M.card
  · obtain ⟨N,hNQ,hN,hmaxN⟩ := exists_max_pack (Prod.fst : L×L → L) Prod.snd Q
    by_cases hbigN : m ≤ N.card
    · obtain ⟨M',hM',hMc⟩ := exists_subset_card_eq hbig
      obtain ⟨N',hN',hNc⟩ := exists_subset_card_eq hbigN
      have hMf : Pack (fun i => f₀ i) (fun i => f₀ (p i)) M' := by
        constructor
        · intro i hi he
          exact hM.1 i (hM' hi) (f₀.injective he)
        · intro i hi j hj hne
          rw [disjoint_left]
          intro x hx hy
          have hp := disjoint_left.mp (hM.2 i (hM' hi) j (hM' hj) hne)
          have aux : ∀ q : A, x ∈ ends (fun i => f₀ i) (fun i => f₀ (p i)) q →
              ∃ u ∈ ends (id : A → A) p q, f₀ u = x := by
            intro q hq
            rcases mem_ends.mp hq with he | he
            · exact ⟨q,mem_ends.mpr (Or.inl rfl),he.symm⟩
            · exact ⟨p q,mem_ends.mpr (Or.inr rfl),he.symm⟩
          obtain ⟨u,hu,he⟩ := aux i hx
          obtain ⟨v,hv,he'⟩ := aux j hy
          have huv := f₀.injective (he.trans he'.symm)
          exact hp hu (huv.symm ▸ hv)
      obtain ⟨σ,e,hσ⟩ := perm_match_packs hMf (pack_mono hN hN') (hMc.trans hNc.symm)
      let f : A ↪ L := f₀.trans σ.toEmbedding
      have hsub : M' ⊆ E.filter (fun i => b ≤ (pairLists C f p i).card) := by
        intro i hi
        refine mem_filter.mpr ⟨hME (hM' hi),?_⟩
        have he := hσ ⟨i,hi⟩
        have hq := (mem_filter.mp (hNQ (hN' (e ⟨i,hi⟩).property))).2.2
        change b ≤ (C (σ (f₀ i)) ∩ C (σ (f₀ (p i)))).card
        rw [he.1,he.2]
        exact hq
      obtain ⟨z,hz,hmem⟩ := finish f (hMc.symm.le.trans (card_le_card hsub))
      exact ⟨f,z,hz,hmem⟩
    · let X := support (Prod.fst : L×L → L) Prod.snd N
      have hX : X.card=2*N.card := support_card hN
      let Y := (univ : Finset L) \ X
      have hY : Y.card + X.card=k := by
        have := card_sdiff_add_card_eq_card (subset_univ X)
        simpa [Y,hl] using this
      let g : A ↪ Y := (Function.Embedding.nonempty_of_card_le
        (by simp only [Fintype.card_coe]; omega : Fintype.card A ≤ Fintype.card Y)).some
      let f : A ↪ L := g.trans ⟨Subtype.val,Subtype.coe_injective⟩
      have hf : ∀ i, f i ∉ X := fun i => (mem_sdiff.mp (g i).property).2
      refine ⟨f,?_⟩
      apply hall_on
      by_contra hn
      obtain ⟨J,hJE,hJ,hstrong⟩ := mixed_deficit C f p t₁ t₂ t₃ E k d b h w hu hd hh hb h3 h2 rfl hn
      have hloop : ∀ i ∈ J, p i ≠ i := by
        intro i hi he
        have hh := hlt i (hJE hi)
        rw [he] at hh
        omega
      have hrev : ∀ i ∈ J, ∀ j ∈ J, p i=j → p j≠i := by
        intro i hi j hj he he'
        have u := hlt i (hJE hi)
        have v := hlt j (hJE hj)
        rw [he] at u
        rw [he'] at v
        omega
      have hcover : ∀ x y, DistTwo p J x y → x ∈ (∅ : Finset A) ∨ y ∈ (∅ : Finset A) := by
        intro x y hxy
        have hne : f x ≠ f y := fun he => hxy.1 (f.injective he)
        have hq : (f x,f y) ∈ Q := mem_filter.mpr ⟨mem_univ _,hne,hstrong _ _ hxy⟩
        exact False.elim ((pack_cover hNQ hN hmaxN hq hne).elim (hf x) (hf y))
      have hc := distance_two_count p J ∅ hloop hrev hcover
      simp only [card_empty,Nat.mul_zero,Nat.add_zero] at hc
      omega
  · by_cases hhall : ∀ K ⊆ E.disjSum (univ : Finset H),
        K.card ≤ (K.biUnion (Sum.elim (pairLists C f₀ p) (tripleLists C f₀ t₁ t₂ t₃))).card
    · obtain ⟨z,hz,hmem⟩ := hall_on _ _ hhall
      exact ⟨f₀,z,hz,hmem⟩
    obtain ⟨J,hJE,hJ,hstrong⟩ := mixed_deficit C f₀ p t₁ t₂ t₃ E k d b h w hu hd hh hb h3 h2 rfl hhall
    obtain ⟨N,hNJ,hN,hmaxN⟩ := exists_max_pack (id : A → A) p J
    have hNc := hmax N (hNJ.trans hJE) hN
    have hr := hrepair M hME hM hmax (by omega)
    have hsize : 3*m+2*N.card ≤ 2*J.card := by omega
    obtain ⟨σ,hσ⟩ := two_thirds_repair p J N rank (fun i hi => hlt i (hJE hi)) hNJ hN hmaxN m hsize
    let f : A ↪ L := σ.toEmbedding.trans f₀
    have hsub : (J.filter (fun i => DistTwo p J (σ i) (σ (p i)))) ⊆
        E.filter (fun i => b ≤ (pairLists C f p i).card) := by
      intro i hi
      have hx := mem_filter.mp hi
      exact mem_filter.mpr ⟨hJE hx.1,hstrong _ _ hx.2⟩
    obtain ⟨z,hz,hmem⟩ := finish f (hσ.trans (card_le_card hsub))
    exact ⟨f,z,hz,hmem⟩

/-- Uniform corollary of the matching-sensitive theorem. -/
theorem mixed_repair (C : L → Finset U) (p : A → A)
    (t₁ t₂ t₃ : H → A) (E : Finset A) (rank : A → ℕ) (k d b h : ℕ)
    (hl : Fintype.card L = k) (hu : Fintype.card U = k)
    (ha : Fintype.card A = b+h+1) (hh : Fintype.card H = h)
    (hb : E.card+h=b) (hab : Fintype.card A+b ≤ k)
    (hD : 28*d ≤ 9*k) (h3 : 3*d+h ≤ k)
    (hd : ∀ x, k ≤ (C x).card+d)
    (hlt : ∀ i ∈ E, rank (p i) < rank i) :
    ∃ (f : A ↪ L) (z : (E.disjSum (univ : Finset H)) → U),
      Injective z ∧ ∀ i : ↥(E.disjSum (univ : Finset H)), z i ∈ Sum.elim (pairLists C f p) (tripleLists C f t₁ t₂ t₃) i := by
  apply mixed_repair_criterion C p t₁ t₂ t₃ E rank k d b h hl hu ha hh hb hab h3 ?_ hd hlt
  intro M _ _ _ hm
  omega

/-- A second uniform corollary, allowing d up to k/3 when b is smaller. -/
theorem mixed_repair_order (C : L → Finset U) (p : A → A)
    (t₁ t₂ t₃ : H → A) (E : Finset A) (rank : A → ℕ) (k d b h : ℕ)
    (hl : Fintype.card L = k) (hu : Fintype.card U = k)
    (ha : Fintype.card A = b+h+1) (hh : Fintype.card H = h)
    (hb : E.card+h=b) (hab : Fintype.card A+b ≤ k)
    (hD : 5*b+2*h+14*d ≤ 7*k+4) (h3 : 3*d+h ≤ k)
    (hd : ∀ x, k ≤ (C x).card+d)
    (hlt : ∀ i ∈ E, rank (p i) < rank i) :
    ∃ (f : A ↪ L) (z : (E.disjSum (univ : Finset H)) → U),
      Injective z ∧ ∀ i : ↥(E.disjSum (univ : Finset H)), z i ∈ Sum.elim (pairLists C f p) (tripleLists C f t₁ t₂ t₃) i := by
  apply mixed_repair_criterion C p t₁ t₂ t₃ E rank k d b h hl hu ha hh hb hab h3 ?_ hd hlt
  intro M _ _ _ hm
  omega

#print axioms mixed_hall
#print axioms mixed_deficit
#print axioms mixed_repair_criterion
#print axioms mixed_repair_order
#print axioms mixed_repair
end Global580
