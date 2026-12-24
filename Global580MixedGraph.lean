import Global580MixedHall
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace Global580
open Finset Function SimpleGraph
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
variable {V A B : Type*} [Fintype V] [Fintype A] [Fintype B]

/-- A tree's parent edges exhaust its edge set. -/
theorem parent_orientation (R : SimpleGraph V) (hR : R.IsTree) (r : V) :
    ∃ p : V → V, (∀ x ≠ r, R.Adj x (p x) ∧
      R.dist (p x) r + 1 = R.dist x r) ∧
      (∀ x y, R.Adj x y → (x ≠ r ∧ p x = y) ∨ (y ≠ r ∧ p y = x)) := by
  classical
  obtain ⟨p,hp⟩ := parent_exists R hR r
  let E := (univ.erase r : Finset V)
  let edge : E → R.edgeSet := fun i =>
    ⟨s(i.val,p i.val), (hp i.val (ne_of_mem_erase i.property)).1⟩
  have hedge : Injective edge := by
    intro i j he
    apply Subtype.ext
    rcases Sym2.eq_iff.mp (congrArg Subtype.val he) with h | h
    · exact h.1
    · have h1 := (hp i.val (ne_of_mem_erase i.property)).2
      have h2 := (hp j.val (ne_of_mem_erase j.property)).2
      rw [h.2] at h1
      rw [←h.1] at h2
      omega
  have hcard : Fintype.card E = Fintype.card R.edgeSet := by
    have h := hR.card_edgeFinset
    rw [←card_edgeSet] at h
    simp only [Fintype.card_coe,E,card_erase_of_mem (mem_univ r),card_univ]
    omega
  have hs := ((Fintype.bijective_iff_injective_and_card edge).mpr ⟨hedge,hcard⟩).2
  refine ⟨p,hp,?_⟩
  intro x y hxy
  obtain ⟨i,hi⟩ := hs ⟨s(x,y),hxy⟩
  have hh := Sym2.eq_iff.mp (congrArg Subtype.val hi)
  rcases hh with h | h
  · exact Or.inl ⟨h.1 ▸ ne_of_mem_erase i.property,h.1 ▸ h.2⟩
  · exact Or.inr ⟨h.1 ▸ ne_of_mem_erase i.property,h.1 ▸ h.2⟩

/-- Literal bipartite tree theorem in the balanced host.  The maximum degree
condition applies to the host's selected high side; target connectors have
degree two or three. -/
theorem mixed_tree_high_degree_union (G : SimpleGraph V) (R : SimpleGraph (A ⊕ B))
    (X : Finset V) (k d : ℕ) (r : A) (hR : R.IsTree)
    (hAA : ∀ x y : A, ¬ R.Adj (Sum.inl x) (Sum.inl y))
    (hBB : ∀ x y : B, ¬ R.Adj (Sum.inr x) (Sum.inr y))
    (hdegR : ∀ j : B, R.degree (Sum.inr j) = 2 ∨ R.degree (Sum.inr j) = 3)
    (hn : Fintype.card V = 2*k) (hx : X.card = k)
    (hab : Fintype.card A + Fintype.card B ≤ k)
    (hD : 28*d ≤ 9*k ∨
      5*Fintype.card B+2*(univ.filter (fun j : B => R.degree (Sum.inr j)=3)).card+14*d ≤ 7*k+4)
    (h3 : 3*d + (univ.filter (fun j : B => R.degree (Sum.inr j)=3)).card ≤ k)
    (hdegree : ∀ x ∈ X, k ≤ G.degree x)
    (hinternal : ∀ x ∈ X, (G.neighborFinset x ∩ X).card ≤ d) :
    ∃ f : R.Copy G, (∀ i : A, f (Sum.inl i) ∈ X) ∧
      (∀ j : B, f (Sum.inr j) ∉ X) := by
  classical
  let P := (univ.filter (fun j : B => R.degree (Sum.inr j)=2) : Finset B)
  let H := (univ.filter (fun j : B => R.degree (Sum.inr j)=3) : Finset B)
  let b := Fintype.card B
  let h := H.card
  have hPH : P.card+H.card=b := by
    have he : H = univ.filter (fun j : B => ¬ R.degree (Sum.inr j)=2) := by
      ext j
      simp only [H,mem_filter,mem_univ,true_and]
      rcases hdegR j with hj | hj <;> simp [hj]
    rw [he]
    exact card_filter_add_card_filter_not (s := univ) (fun j : B => R.degree (Sum.inr j)=2)
  let s := Set.range (Sum.inl : A → A ⊕ B)
  let t := Set.range (Sum.inr : B → A ⊕ B)
  have hbip : R.IsBipartiteWith s t := by
    constructor
    · rw [Set.disjoint_left]
      rintro v ⟨i,rfl⟩ ⟨j,hj⟩
      cases hj
    · intro x y he
      cases x with
      | inl i =>
        cases y with
        | inl j => exact (hAA i j he).elim
        | inr j => exact Or.inl ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
      | inr i =>
        cases y with
        | inl j => exact Or.inr ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
        | inr j => exact (hBB i j he).elim
  have hsum := isBipartiteWith_sum_degrees_eq_card_edges' (s := s.toFinset) (t := t.toFinset) (by simpa using hbip)
  have ht : t.toFinset = (univ : Finset B).map (Function.Embedding.inr : B ↪ A ⊕ B) := by
    ext v
    cases v <;> simp [t]
  rw [ht,sum_map] at hsum
  have hsum' : ∑ j : B, R.degree (Sum.inr j) = 2*P.card+3*H.card := by
    have he : P ∪ H = univ := by
      ext j; simp only [mem_union,P,H,mem_filter,mem_univ,true_and,iff_true]
      exact hdegR j
    have hd : Disjoint P H := by
      rw [Finset.disjoint_left]
      intro j hj hj'
      have u := (mem_filter.mp hj).2
      have v := (mem_filter.mp hj').2
      omega
    rw [←he,sum_union hd]
    have hp : ∑ j ∈ P, R.degree (Sum.inr j) = 2*P.card := by
      rw [show (∑ j ∈ P, R.degree (Sum.inr j)) = ∑ _j ∈ P, 2 from
        sum_congr rfl (fun j hj => (mem_filter.mp hj).2)]
      simp [Nat.mul_comm]
    have hh : ∑ j ∈ H, R.degree (Sum.inr j) = 3*H.card := by
      rw [show (∑ j ∈ H, R.degree (Sum.inr j)) = ∑ _j ∈ H, 3 from
        sum_congr rfl (fun j hj => (mem_filter.mp hj).2)]
      simp [Nat.mul_comm]
    rw [hp,hh]
  have htree := hR.card_edgeFinset
  rw [Fintype.card_sum] at htree
  change (∑ j : B, R.degree (Sum.inr j)) = R.edgeFinset.card at hsum
  have ha : Fintype.card A=b+h+1 := by omega
  obtain ⟨par,hpar,hor⟩ := parent_orientation R hR (Sum.inl r)
  have hc : ∀ j : B, ∃ i : A, par (Sum.inr j)=Sum.inl i := by
    intro j
    have hp := (hpar (Sum.inr j) (by simp)).1
    cases he : par (Sum.inr j) with
    | inl i => exact ⟨i,rfl⟩
    | inr i => exact (hBB _ _ (he ▸ hp)).elim
  choose c hc using hc
  let N : B → Finset A := fun j => univ.filter (fun i => R.Adj (Sum.inl i) (Sum.inr j))
  have hcN : ∀ j, c j ∈ N j := by
    intro j
    have hp := (hpar (Sum.inr j) (by simp)).1
    rw [hc j] at hp
    exact mem_filter.mpr ⟨mem_univ _,hp.symm⟩
  have hNcard : ∀ j, (N j).card = R.degree (Sum.inr j) := by
    intro j
    have he : (N j).map (Function.Embedding.inl : A ↪ A ⊕ B) = R.neighborFinset (Sum.inr j) := by
      ext v
      cases v with
      | inl i => simp [N,adj_comm]
      | inr i => simp [N,hBB]
    rw [←card_map (f := (Function.Embedding.inl : A ↪ A ⊕ B)),he,card_neighborFinset_eq_degree]
  have hchild : ∀ j i, i ∈ (N j).erase (c j) →
      i ≠ r ∧ par (Sum.inl i)=Sum.inr j := by
    intro j i hi
    have hne := ne_of_mem_erase hi
    have hadj := (mem_filter.mp (mem_of_mem_erase hi)).2
    rcases hor _ _ hadj with h | h
    · exact ⟨by simpa using h.1,h.2⟩
    · exact (hne (Sum.inl.inj (h.2.symm.trans (hc j)))).elim
  have hpc : ∀ j : P, ∃ i : A, (N j).erase (c j) = {i} := by
    intro j
    apply card_eq_one.mp
    rw [card_erase_of_mem (hcN j),hNcard,(mem_filter.mp j.property).2]
  choose child hpc using hpc
  have hchildmem : ∀ j : P, child j ∈ (N j).erase (c j) := by
    intro j; rw [hpc j]; simp
  have hcinj : Injective child := by
    intro i j he
    have h1 := (hchild i (child i) (hchildmem i)).2
    have h2 := (hchild j (child j) (hchildmem j)).2
    rw [he,h2] at h1
    exact Subtype.ext (Sum.inr.inj h1.symm)
  let E := (univ : Finset P).image child
  let e : P ≃ E := Equiv.ofBijective
    (fun j => ⟨child j,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩)
    ⟨fun i j he => hcinj (congrArg Subtype.val he),by
      intro x
      obtain ⟨j,_,he⟩ := mem_image.mp x.property
      exact ⟨j,Subtype.ext he⟩⟩
  let p : A → A := fun i => if hi : i ∈ E then c (e.symm ⟨i,hi⟩) else i
  have hp : ∀ j : P, p (child j) = c j := by
    intro j
    rw [show p (child j) = c (e.symm (e j)) from by
      have hj : child j ∈ E := mem_image.mpr ⟨j,mem_univ _,rfl⟩
      simp only [p]
      rw [dif_pos hj]
      rfl]
    simp
  let rank : A → ℕ := fun i => R.dist (Sum.inl i) (Sum.inl r)
  have hlt : ∀ i ∈ E, rank (p i) < rank i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    rw [hp]
    have hh := hchild j (child j) (hchildmem j)
    have h1 := (hpar (Sum.inl (child j)) (by simpa using hh.1)).2
    have h2 := (hpar (Sum.inr j) (by simp)).2
    rw [hh.2] at h1
    rw [hc j] at h2
    change R.dist (Sum.inl (c j)) (Sum.inl r) < R.dist (Sum.inl (child j)) (Sum.inl r)
    omega
  have htc : ∀ j : H, ∃ i l : A, i ≠ l ∧ (N j).erase (c j) = {i,l} := by
    intro j
    apply card_eq_two.mp
    rw [card_erase_of_mem (hcN j),hNcard,(mem_filter.mp j.property).2]
  choose t₂ t₃ ht23 using htc
  let t₁ : H → A := fun j => c j
  let U := {v : V // v ∉ X}
  let C : X → Finset U := fun x => univ.filter (fun u : U => G.Adj x.val u.val)
  have hu : Fintype.card U = k := by
    have h := Fintype.card_subtype_compl (fun v : V => v ∈ X)
    simp only [Fintype.card_coe] at h
    change Fintype.card U = Fintype.card V-X.card at h
    omega
  have hC : ∀ x : X, k ≤ (C x).card+d := by
    intro x
    have he : (C x).image Subtype.val = G.neighborFinset x.val \ X := by
      ext y
      constructor
      · intro hy
        obtain ⟨u,hU,rfl⟩ := mem_image.mp hy
        exact mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr (mem_filter.mp hU).2,u.property⟩
      · intro hy
        have h := mem_sdiff.mp hy
        exact mem_image.mpr ⟨⟨y,h.2⟩,mem_filter.mpr ⟨mem_univ _,(mem_neighborFinset _ _ _).mp h.1⟩,rfl⟩
    have hcard := congrArg Finset.card he
    rw [card_image_of_injective _ Subtype.coe_injective] at hcard
    have hsum := card_sdiff_add_card_inter (G.neighborFinset x.val) X
    have hdeg := hdegree _ x.property
    have hint := hinternal _ x.property
    rw [G.card_neighborFinset_eq_degree] at hsum
    omega
  have hE : E.card + h = b := by
    rw [card_image_of_injective _ hcinj,card_univ,Fintype.card_coe]
    exact hPH
  have hex : ∃ (f : A ↪ X) (z : ↥(E.disjSum (univ : Finset H)) → U),
      Injective z ∧ ∀ i : ↥(E.disjSum (univ : Finset H)), z i ∈ Sum.elim (pairLists C f p) (tripleLists C f t₁ t₂ t₃) i := by
    rcases hD with hD | hD
    · exact mixed_repair C p t₁ t₂ t₃ E rank k d b h
        (by simpa using hx) hu ha (by simp [h]) hE hab hD h3 hC hlt
    · exact mixed_repair_order C p t₁ t₂ t₃ E rank k d b h
        (by simpa using hx) hu ha (by simp [h]) hE hab hD h3 hC hlt
  obtain ⟨f,z,hz,hmem⟩ := hex
  let W := E.disjSum (univ : Finset H)
  let ix : B → W := fun j => if hj : j ∈ P then
    ⟨Sum.inl (child ⟨j,hj⟩),inl_mem_disjSum.mpr (mem_image.mpr ⟨⟨j,hj⟩,mem_univ _,rfl⟩)⟩
    else ⟨Sum.inr ⟨j,mem_filter.mpr ⟨mem_univ _,(hdegR j).resolve_left (by simpa [P] using hj)⟩⟩,
      inr_mem_disjSum.mpr (mem_univ _)⟩
  have hix : Injective ix := by
    intro i j he
    by_cases hi : i ∈ P <;> by_cases hj : j ∈ P <;> simp only [ix,hi,hj,dif_pos,dif_neg] at he
    · exact congrArg Subtype.val (hcinj (Sum.inl.inj (congrArg Subtype.val he)))
    · cases congrArg Subtype.val he
    · cases congrArg Subtype.val he
    · exact congrArg Subtype.val (Sum.inr.inj (congrArg Subtype.val he))
  let g : A ⊕ B → V := Sum.elim (fun i => (f i).val) (fun j => (z (ix j)).val)
  have hginj : Injective g := by
    intro x y he
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (f.injective (Subtype.ext he))
      | inr j => exact False.elim ((z (ix j)).property (by change g (Sum.inr j) ∈ X; rw [←he]; exact (f i).property))
    | inr i =>
      cases y with
      | inl j => exact False.elim ((z (ix i)).property (by change g (Sum.inr i) ∈ X; rw [he]; exact (f j).property))
      | inr j => exact congrArg Sum.inr (hix (hz (Subtype.ext he)))
  have hgadj : ∀ i j, R.Adj (Sum.inl i) (Sum.inr j) →
      G.Adj (f i).val (z (ix j)).val := by
    intro i j hadj
    have hi : i ∈ N j := mem_filter.mpr ⟨mem_univ _,hadj⟩
    by_cases hj : j ∈ P
    · have hj' : (ix j).val = Sum.inl (child ⟨j,hj⟩) := by simp [ix,hj]
      have hm := hmem (ix j)
      change z (ix j) ∈ Sum.elim (pairLists C f p) (tripleLists C f t₁ t₂ t₃) (ix j).val at hm
      rw [hj'] at hm
      simp only [Sum.elim_inl,Sum.elim_inr,pairLists,tripleLists] at hm
      simp only [mem_inter,hp] at hm
      by_cases hic : i = c j
      · rw [hic]; exact (mem_filter.mp hm.2).2
      · have hmem' := mem_erase.mpr ⟨hic,hi⟩
        rw [hpc ⟨j,hj⟩] at hmem'
        rw [mem_singleton.mp hmem']
        exact (mem_filter.mp hm.1).2
    · have hjH : j ∈ H := mem_filter.mpr ⟨mem_univ _,(hdegR j).resolve_left (by simpa [P] using hj)⟩
      let jj : H := ⟨j,hjH⟩
      have hj' : (ix j).val = Sum.inr jj := by simp [ix,hj,jj]
      have hm := hmem (ix j)
      change z (ix j) ∈ Sum.elim (pairLists C f p) (tripleLists C f t₁ t₂ t₃) (ix j).val at hm
      rw [hj'] at hm
      simp only [Sum.elim_inl,Sum.elim_inr,pairLists,tripleLists] at hm
      simp only [mem_inter,t₁] at hm
      by_cases hic : i=c j
      · rw [hic]; exact (mem_filter.mp hm.1.1).2
      · have hi' : i ∈ (N jj).erase (c jj) := mem_erase.mpr ⟨hic,hi⟩
        rw [(ht23 jj).2,mem_insert,mem_singleton] at hi'
        rcases hi' with he | he
        · rw [he]; exact (mem_filter.mp hm.1.2).2
        · rw [he]; exact (mem_filter.mp hm.2).2
  let copy : R.Copy G := ⟨⟨g,by
    intro x y he
    cases x with
    | inl i =>
      cases y with
      | inl j => exact (hAA i j he).elim
      | inr j => exact hgadj i j he
    | inr i =>
      cases y with
      | inl j => exact (hgadj j i he.symm).symm
      | inr j => exact (hBB i j he).elim⟩,hginj⟩
  exact ⟨copy,fun i => (f i).property,fun j => (z (ix j)).property⟩

#print axioms parent_orientation
#print axioms mixed_tree_high_degree_union
end Global580
