import Global580MixedGraph

namespace Global580
open Finset Function SimpleGraph
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V A B J : Type*} [Fintype V] [Fintype A] [Fintype B] [Fintype J]

/-- The previous 25/78 host condition, now with no matching restriction. -/
theorem mixed_tree_25_78 (G : SimpleGraph V) (R : SimpleGraph (A ⊕ B))
    (X : Finset V) (k d : ℕ) (r : A) (hR : R.IsTree)
    (hAA : ∀ x y : A, ¬ R.Adj (Sum.inl x) (Sum.inl y))
    (hBB : ∀ x y : B, ¬ R.Adj (Sum.inr x) (Sum.inr y))
    (hdegR : ∀ j : B, R.degree (Sum.inr j) = 2 ∨ R.degree (Sum.inr j) = 3)
    (hn : Fintype.card V = 2*k) (hx : X.card = k)
    (hab : Fintype.card A + Fintype.card B ≤ k)
    (hD : 78*d ≤ 25*k)
    (h3 : 26*(univ.filter (fun j : B => R.degree (Sum.inr j)=3)).card ≤ k)
    (hdegree : ∀ x ∈ X, k ≤ G.degree x)
    (hinternal : ∀ x ∈ X, (G.neighborFinset x ∩ X).card ≤ d) :
    ∃ f : R.Copy G, (∀ i : A, f (Sum.inl i) ∈ X) ∧ (∀ j : B, f (Sum.inr j) ∉ X) := by
  apply mixed_tree_high_degree_union G R X k d r hR hAA hBB hdegR hn hx hab
    (Or.inl (by omega)) (by omega) hdegree hinternal

/-- Odd host order: the same theorem, with the ceiling degree threshold. -/
theorem mixed_tree_odd_order (G : SimpleGraph V) (R : SimpleGraph (A ⊕ B))
    (X : Finset V) (k d : ℕ) (r : A) (hR : R.IsTree)
    (hAA : ∀ x y : A, ¬ R.Adj (Sum.inl x) (Sum.inl y))
    (hBB : ∀ x y : B, ¬ R.Adj (Sum.inr x) (Sum.inr y))
    (hdegR : ∀ j : B, R.degree (Sum.inr j) = 2 ∨ R.degree (Sum.inr j) = 3)
    (hn : Fintype.card V = 2*k+1) (hx : X.card = k)
    (hab : Fintype.card A + Fintype.card B ≤ k)
    (hD : 28*d ≤ 9*k ∨
      5*Fintype.card B+2*(univ.filter (fun j : B => R.degree (Sum.inr j)=3)).card+14*d ≤ 7*k+4)
    (h3 : 3*d + (univ.filter (fun j : B => R.degree (Sum.inr j)=3)).card ≤ k)
    (hdegree : ∀ x ∈ X, k+1 ≤ G.degree x)
    (hinternal : ∀ x ∈ X, (G.neighborFinset x ∩ X).card ≤ d) :
    ∃ f : R.Copy G, (∀ i : A, f (Sum.inl i) ∈ X) ∧ (∀ j : B, f (Sum.inr j) ∉ X) := by
  classical
  have hout : ∃ v : V, v ∉ X := by
    by_contra! h
    have he : X=univ := eq_univ_of_forall h
    rw [he,card_univ] at hx
    omega
  obtain ⟨v,hv⟩ := hout
  let S : Set V := {v}ᶜ
  letI : DecidableEq S := fun x y => Classical.propDecidable (x=y)
  let F := G.induce S
  let Y : Finset S := univ.filter (fun x : S => x.val ∈ X)
  have hcS : Fintype.card S = 2*k := by
    let e : S ≃ ↥(univ.erase v : Finset V) :=
      ⟨fun x => ⟨x.val,mem_erase.mpr ⟨x.property,mem_univ _⟩⟩,
        fun x => ⟨x.val,(mem_erase.mp x.property).1⟩,
        fun _ => rfl,fun _ => rfl⟩
    rw [Fintype.card_congr e,Fintype.card_coe,card_erase_of_mem (mem_univ v),card_univ,hn]
    omega
  have hY : Y.map (Function.Embedding.subtype S) = X := by
    ext x
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hy).2
    · intro h
      have hS : x ∈ S := by
        simp [S]
        exact fun he => hv (he ▸ h)
      have hmem : (⟨x,hS⟩ : S) ∈ Y := by simp [Y,h]
      exact mem_map.mpr ⟨⟨x,hS⟩,hmem,rfl⟩
  have hy : Y.card = k := by
    have h := congrArg Finset.card hY
    rw [card_map] at h
    omega
  have hdeg : ∀ y ∈ Y, k ≤ F.degree y := by
    intro y hy
    have he : (F.neighborFinset y).map (Function.Embedding.subtype S) = (G.neighborFinset y.val).erase v := by
      ext x
      constructor
      · intro h
        obtain ⟨z,hz,rfl⟩ := mem_map.mp h
        exact mem_erase.mpr ⟨z.property,(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset F y z).mp hz)⟩
      · intro h
        have hS : x ∈ S := (mem_erase.mp h).1
        have hmem : (⟨x,hS⟩ : S) ∈ F.neighborFinset y :=
          (mem_neighborFinset F y _).mpr ((mem_neighborFinset G _ _).mp (mem_erase.mp h).2)
        exact mem_map.mpr ⟨⟨x,hS⟩,hmem,rfl⟩
    have h := congrArg Finset.card he
    rw [card_map,F.card_neighborFinset_eq_degree] at h
    have hsmall := pred_card_le_card_erase (s := G.neighborFinset y.val) (a := v)
    rw [G.card_neighborFinset_eq_degree] at hsmall
    have hh := hdegree y.val (mem_filter.mp hy).2
    omega
  have hint : ∀ y ∈ Y, (F.neighborFinset y ∩ Y).card ≤ d := by
    intro y hy
    have hsub : (F.neighborFinset y ∩ Y).map (Function.Embedding.subtype S) ⊆ G.neighborFinset y.val ∩ X := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
      have hz' := mem_inter.mp hz
      exact mem_inter.mpr ⟨(mem_neighborFinset _ _ _).mpr ((mem_neighborFinset F y z).mp hz'.1),
        (mem_filter.mp hz'.2).2⟩
    have h := card_le_card hsub
    rw [card_map] at h
    exact h.trans (hinternal y.val (mem_filter.mp hy).2)
  obtain ⟨f,hf,hf'⟩ := mixed_tree_high_degree_union F R Y k d r hR hAA hBB hdegR hcS hy hab hD h3 hdeg hint
  let g : R.Copy G := ⟨⟨fun x => (f x).val,by
    intro x y h
    exact f.toHom.map_adj h⟩,fun i j he => f.injective' (Subtype.ext he)⟩
  exact ⟨g,fun i => (mem_filter.mp (hf i)).2,fun j hj => hf' j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

/-- Add a set of new, independent leaves, each attached to a specified core vertex. -/
def attachLeaves (R : SimpleGraph (A ⊕ B)) (parent : J → A) :
    SimpleGraph ((A ⊕ B) ⊕ J) where
  Adj x y := match x,y with
    | Sum.inl x, Sum.inl y => R.Adj x y
    | Sum.inl x, Sum.inr j => x = Sum.inl (parent j)
    | Sum.inr j, Sum.inl x => x = Sum.inl (parent j)
    | Sum.inr _, Sum.inr _ => False
  symm := by intro x y h; cases x <;> cases y <;> first | exact h | exact h.symm
  loopless := ⟨by intro x; cases x <;> first | exact R.loopless.irrefl _ | exact id⟩

/-- Full greedy/Hall restoration of the removed leaf class, without requiring
new leaves to land on the low side. -/
theorem restore_leaves (G : SimpleGraph V) (R : SimpleGraph (A ⊕ B))
    (parent : J → A) (f : R.Copy G) (k : ℕ)
    (hsize : Fintype.card A + Fintype.card B + Fintype.card J ≤ k)
    (hd : ∀ i : A, k ≤ G.degree (f (Sum.inl i))) :
    ∃ g : (attachLeaves R parent).Copy G, ∀ x : A ⊕ B, g (Sum.inl x)=f x := by
  classical
  let used := (univ : Finset (A ⊕ B)).image f
  have hc : used.card = Fintype.card A+Fintype.card B := by
    unfold used
    rw [card_image_of_injective _ (show Injective (fun x => f x) from f.injective'),card_univ,Fintype.card_sum]
  let D : J → Finset V := fun j => G.neighborFinset (f (Sum.inl (parent j))) \ used
  have hD : ∀ j, Fintype.card J ≤ (D j).card := by
    intro j
    have h := card_sdiff_add_card_inter (G.neighborFinset (f (Sum.inl (parent j)))) used
    have h' := card_le_card (inter_subset_right (s₁ := G.neighborFinset (f (Sum.inl (parent j)))) (s₂ := used))
    rw [G.card_neighborFinset_eq_degree] at h
    have hh := hd (parent j)
    change _ + _ = _ at h
    change Fintype.card J ≤ (G.neighborFinset (f (Sum.inl (parent j))) \ used).card
    omega
  have hhall : ∀ K ⊆ (univ : Finset J), K.card ≤ (K.biUnion D).card := by
    intro K hK
    rcases K.eq_empty_or_nonempty with he | he
    · simp [he]
    · obtain ⟨j,hj⟩ := he
      exact (card_le_univ (s := K)).trans ((hD j).trans (card_le_card (subset_biUnion_of_mem D hj)))
  obtain ⟨z,hz,hmem⟩ := hall_on univ D hhall
  let q : J → V := fun j => z ⟨j,mem_univ _⟩
  have hq : ∀ j, q j ∈ D j := fun j => hmem ⟨j,mem_univ _⟩
  let g : (A ⊕ B) ⊕ J → V := Sum.elim f q
  have hginj : Injective g := by
    intro x y he
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (f.injective' he)
      | inr j =>
        have hh : q j ∈ used := mem_image.mpr ⟨i,mem_univ _,he⟩
        exact False.elim ((mem_sdiff.mp (hq j)).2 hh)
    | inr i =>
      cases y with
      | inl j =>
        have hh : q i ∈ used := mem_image.mpr ⟨j,mem_univ _,he.symm⟩
        exact False.elim ((mem_sdiff.mp (hq i)).2 hh)
      | inr j => exact congrArg Sum.inr (congrArg Subtype.val (hz he))
  let copy : (attachLeaves R parent).Copy G := ⟨⟨g,by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact f.toHom.map_adj h
      | inr j =>
        change i = Sum.inl (parent j) at h
        subst i
        exact (mem_neighborFinset _ _ _).mp (mem_sdiff.mp (hq j)).1
    | inr i =>
      cases y with
      | inl j =>
        change j = Sum.inl (parent i) at h
        subst j
        exact ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp (hq i)).1).symm
      | inr j => exact False.elim h⟩,hginj⟩
  exact ⟨copy,fun _ => rfl⟩

/-- Both parities and simultaneous restoration of all original B-leaves. -/
theorem mixed_tree_with_leaves (G : SimpleGraph V) (R : SimpleGraph (A ⊕ B))
    (parent : J → A) (X : Finset V) (k d ε : ℕ) (r : A) (hR : R.IsTree)
    (hAA : ∀ x y : A, ¬ R.Adj (Sum.inl x) (Sum.inl y))
    (hBB : ∀ x y : B, ¬ R.Adj (Sum.inr x) (Sum.inr y))
    (hdegR : ∀ j : B, R.degree (Sum.inr j) = 2 ∨ R.degree (Sum.inr j) = 3)
    (hn : Fintype.card V = 2*k+ε) (he : ε ≤ 1) (hx : X.card = k)
    (hab : Fintype.card A + Fintype.card B + Fintype.card J ≤ k)
    (hD : 28*d ≤ 9*k ∨
      5*Fintype.card B+2*(univ.filter (fun j : B => R.degree (Sum.inr j)=3)).card+14*d ≤ 7*k+4)
    (h3 : 3*d + (univ.filter (fun j : B => R.degree (Sum.inr j)=3)).card ≤ k)
    (hdegree : ∀ x ∈ X, k+ε ≤ G.degree x)
    (hinternal : ∀ x ∈ X, (G.neighborFinset x ∩ X).card ≤ d) :
    ∃ g : (attachLeaves R parent).Copy G,
      (∀ i : A, g (Sum.inl (Sum.inl i)) ∈ X) ∧
      (∀ j : B, g (Sum.inl (Sum.inr j)) ∉ X) := by
  have hab' : Fintype.card A + Fintype.card B ≤ k := by omega
  have hex : ∃ f : R.Copy G, (∀ i : A, f (Sum.inl i) ∈ X) ∧ (∀ j : B, f (Sum.inr j) ∉ X) := by
    by_cases h0 : ε=0
    · exact mixed_tree_high_degree_union G R X k d r hR hAA hBB hdegR (by omega) hx hab' hD h3
        (fun x hx => by have hh := hdegree x hx; omega) hinternal
    · exact mixed_tree_odd_order G R X k d r hR hAA hBB hdegR (by omega) hx hab' hD h3
        (fun x hx => by have hh := hdegree x hx; omega) hinternal
  obtain ⟨f,hf,hf'⟩ := hex
  obtain ⟨g,hg⟩ := restore_leaves G R parent f k hab (fun i => by have hh := hdegree _ (hf i); omega)
  exact ⟨g,fun i => hg _ ▸ hf i,fun j => hg _ ▸ hf' j⟩

/-- Parameter separation for the infinite example in the manuscript. -/
theorem residual_example_arithmetic (q : ℕ) (hq : 1 ≤ q) :
    let k := 312*q
    let d := 100*q
    let b := 156*q-1
    let v := 39*q
    let m := b-(k-2*d)
    78*d=25*k ∧ 28*d≤9*k ∧ 2*b+1≤k ∧
      v<m ∧ 4*b>4*k-7*d ∧ b+v+m-2≥k-d := by
  dsimp
  omega

#print axioms mixed_tree_25_78
#print axioms mixed_tree_odd_order
#print axioms restore_leaves
#print axioms mixed_tree_with_leaves
#print axioms residual_example_arithmetic
end Global580
