import Erdos580.StrictCore

namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

section
variable {V W I : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype I] [DecidableEq I]

/-- A path with c+1 fresh vertices, attached to an already occupied vertex. -/
structure FreshPath (G : SimpleGraph V) (x : V) (S : Finset V) (c : Nat) where
  f : Fin (c+1) → V
  inj : Function.Injective f
  mem : ∀ i, f i ∈ S
  first : G.Adj x (f 0)
  next : ∀ i : Fin c, G.Adj (f i.castSucc) (f i.succ)

/-- A path-extension certificate. The edge condition is about actual target edges,
not merely cardinalities. It rules out every unaccounted cross-edge. -/
structure PathStep (T : SimpleGraph W) (A : Finset W) (c : Nat) where
  root : W
  root_mem : root ∈ A
  w : Fin (c+1) → W
  inj : Function.Injective w
  fresh : ∀ i, w i ∉ A
  edges : ∀ u ∈ A ∪ univ.image w, ∀ v ∈ A ∪ univ.image w, T.Adj u v →
    (u ∈ A ∧ v ∈ A) ∨
    (u = root ∧ v = w 0) ∨ (v = root ∧ u = w 0) ∨
    (∃ i : Fin c, (u = w i.castSucc ∧ v = w i.succ) ∨
      (v = w i.castSucc ∧ u = w i.succ))

def PathStep.enlarged {T : SimpleGraph W} {A : Finset W} {c : Nat}
    (P : PathStep T A c) : Finset W :=
  A ∪ univ.image P.w

/-- A schedule counts full blocks and reserve vertices separately. -/
inductive PathPlan (T : SimpleGraph W) (ell : Nat) : Finset W → Nat → Nat → Prop
| done : PathPlan T ell univ 0 0
| full {A : Finset W} {c b r : Nat} (P : PathStep T A c) (hc : c+1 = ell) :
    PathPlan T ell P.enlarged b r → PathPlan T ell A (b+1) r
| short {A : Finset W} {c b r : Nat} (P : PathStep T A c) (hc : c+1 < ell) :
    PathPlan T ell P.enlarged b r → PathPlan T ell A b (r+c+1)

/-- Partial embedding on an actual subset of the target. -/
structure PartialCopy (G : SimpleGraph V) (T : SimpleGraph W) (A : Finset W) (f : W → V) : Prop where
  inj : Set.InjOn f (A : Set W)
  edges : ∀ u ∈ A, ∀ v ∈ A, T.Adj u v → G.Adj (f u) (f v)

/-- Extend a partial copy by an entire fresh path, keeping old images. -/
theorem extend_path_copy (G : SimpleGraph V) (T : SimpleGraph W)
    (A : Finset W) (f : W → V) (hf : PartialCopy G T A f)
    {c : Nat} (P : PathStep T A c) (S : Finset V) (Q : FreshPath G (f P.root) S c)
    (hdis : Disjoint S (A.image f)) :
    ∃ g : W → V, PartialCopy G T P.enlarged g ∧
      (∀ u ∈ A, g u = f u) ∧
      P.enlarged.image g = A.image f ∪ univ.image Q.f := by
  classical
  let g : W → V := fun x =>
    if h : ∃ i : Fin (c+1), P.w i = x then Q.f (Classical.choose h) else f x
  have hgA : ∀ x ∈ A, g x = f x := by
    intro x hx
    have hno : ¬ ∃ i, P.w i = x := by
      rintro ⟨i,hi⟩
      exact P.fresh i (hi ▸ hx)
    simp [g,hno]
  have hgw : ∀ i, g (P.w i) = Q.f i := by
    intro i
    have he : ∃ j, P.w j = P.w i := ⟨i,rfl⟩
    have hi : Classical.choose he = i := P.inj (Classical.choose_spec he)
    simp [g,he,hi]
  refine ⟨g,⟨?_,?_⟩,hgA,?_⟩
  · intro u hu v hv huv
    change u ∈ P.enlarged at hu
    change v ∈ P.enlarged at hv
    rw [PathStep.enlarged,Finset.mem_union] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact hf.inj hu hv (by simpa only [hgA u hu,hgA v hv] using huv)
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      have he : f u = Q.f j := by simpa only [hgA u hu,hgw] using huv
      exact False.elim (Finset.disjoint_left.mp hdis (Q.mem j)
        (Finset.mem_image.mpr ⟨u,hu,he⟩))
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      have he : Q.f i = f v := by simpa only [hgw,hgA v hv] using huv
      exact False.elim (Finset.disjoint_left.mp hdis (Q.mem i)
        (Finset.mem_image.mpr ⟨v,hv,he.symm⟩))
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      exact congrArg P.w (Q.inj (by simpa only [hgw] using huv))
  · intro u hu v hv huv
    rcases P.edges u hu v hv huv with h | h | h | h
    · rw [hgA u h.1,hgA v h.2]
      exact hf.edges u h.1 v h.2 huv
    · rcases h with ⟨rfl,rfl⟩
      rw [hgA _ P.root_mem,hgw]
      exact Q.first
    · rcases h with ⟨rfl,rfl⟩
      rw [hgw,hgA _ P.root_mem]
      exact Q.first.symm
    · obtain ⟨i,hi | hi⟩ := h
      · rcases hi with ⟨rfl,rfl⟩
        simpa only [hgw] using Q.next i
      · rcases hi with ⟨rfl,rfl⟩
        simpa only [hgw] using (Q.next i).symm
  · ext z
    simp only [PathStep.enlarged,Finset.mem_image,Finset.mem_union,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨u,hu,rfl⟩
      rcases hu with hu | ⟨i,rfl⟩
      · exact Or.inl ⟨u,hu,(hgA _ hu).symm⟩
      · exact Or.inr ⟨i,(hgw i).symm⟩
    · rintro (⟨u,hu,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨u,Or.inl hu,hgA _ hu⟩
      · exact ⟨P.w i,Or.inr ⟨i,rfl⟩,hgw i⟩

/-- Greedily grow a path in a reservoir. The forbidden set is charged only
inside R, so occupied blocks do not consume its budget. -/
theorem reserve_path (G : SimpleGraph V) (J R U : Finset V) (hR : R ⊆ J)
    (d : Nat) (hdeg : ∀ v ∈ J, d ≤ cutDegree G R v)
    (x : V) (hx : x ∈ J) (c : Nat) (hbudget : (U ∩ R).card+c+1 ≤ d) :
    Nonempty (FreshPath G x (R \ U) c) := by
  classical
  induction c with
  | zero =>
    have hcard : (U ∩ R).card < (neighbors G x ∩ R).card := by
      have h := hdeg x hx
      unfold cutDegree at h
      omega
    obtain ⟨v,hv,hfree⟩ := free_neighbor (neighbors G x ∩ R) (U ∩ R) hcard
    have hvR := (Finset.mem_inter.mp hv).2
    have hnot : v ∉ U := fun hu => hfree (Finset.mem_inter.mpr ⟨hu,hvR⟩)
    exact ⟨⟨fun _ => v,fun i j _ => Fin.ext (by omega),
      fun _ => Finset.mem_sdiff.mpr ⟨hvR,hnot⟩,
      (mem_neighbors_iff G x v).mp (Finset.mem_inter.mp hv).1,fun i => Fin.elim0 i⟩⟩
  | succ c ih =>
    obtain ⟨Q⟩ := ih (by omega)
    let F : Finset V := univ.image Q.f
    have hF : F.card = c+1 := by simp [F, Finset.card_image_of_injective _ Q.inj]
    have hlast : Q.f (Fin.last c) ∈ J := hR (Finset.mem_sdiff.mp (Q.mem _)).1
    have hbound := hdeg _ hlast
    have hcard : ((U ∩ R) ∪ F).card < (neighbors G (Q.f (Fin.last c)) ∩ R).card := by
      have hc := Finset.card_union_le (U ∩ R) F
      unfold cutDegree at hbound
      omega
    obtain ⟨z,hz,hfree⟩ := free_neighbor _ _ hcard
    have hzR := (Finset.mem_inter.mp hz).2
    have hzU : z ∉ U := fun h => hfree (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h,hzR⟩))
    have hzF : z ∉ F := fun h => hfree (Finset.mem_union_right _ h)
    have hzadj := (mem_neighbors_iff G (Q.f (Fin.last c)) z).mp (Finset.mem_inter.mp hz).1
    let g : Fin (c+2) → V := Fin.snoc Q.f z
    have hgcast : ∀ i : Fin (c+1), g i.castSucc = Q.f i := by simp [g]
    have hglast : g (Fin.last (c+1)) = z := by simp [g]
    refine ⟨⟨g,?_,?_,?_,?_⟩⟩
    · intro i
      refine Fin.lastCases (motive := fun i => ∀ j, g i = g j → i = j) ?_ (fun i' => ?_) i
      · intro j
        refine Fin.lastCases (motive := fun j => g (Fin.last (c+1)) = g j → Fin.last (c+1) = j) ?_ (fun j' => ?_) j
        · intro _; rfl
        · intro he
          have hv : z = Q.f j' := by simpa only [hglast,hgcast] using he
          exact False.elim (hzF (Finset.mem_image.mpr ⟨j',Finset.mem_univ _,hv.symm⟩))
      · intro j
        refine Fin.lastCases (motive := fun j => g i'.castSucc = g j → i'.castSucc = j) ?_ (fun j' => ?_) j
        · intro he
          have hv : Q.f i' = z := by simpa only [hglast,hgcast] using he
          exact False.elim (hzF (Finset.mem_image.mpr ⟨i',Finset.mem_univ _,hv⟩))
        · intro he
          exact congrArg Fin.castSucc (Q.inj (by simpa only [hgcast] using he))
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [hglast]; exact Finset.mem_sdiff.mpr ⟨hzR,hzU⟩
      · rw [hgcast]; exact Q.mem j
    · have h0 : (0 : Fin (c+2)) = (0 : Fin (c+1)).castSucc := by ext; rfl
      rw [h0,hgcast]
      exact Q.first
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · have h1 : (Fin.last c).succ = Fin.last (c+1) := by ext; simp
        rw [h1,hgcast,hglast]
        exact hzadj
      · have h1 : j.castSucc.succ = j.succ.castSucc := by ext; simp
        rw [h1,hgcast,hgcast]
        exact Q.next j

end

#print axioms extend_path_copy
#print axioms reserve_path
end Erdos580
