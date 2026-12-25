import Erdos580.ReserveConnectivity
import Erdos580.ReserveExistence

namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Join a shortest reservoir path to a disjoint long bare path, consuming
only the needed prefix. The cost inside the reservoir is at most nine. -/
theorem join_paths (G : SimpleGraph V) (H R U F : Finset V)
    (hRH : R⊆H) (hF : F⊆H\(U∪R))
    (x : V) (c : Nat) (hc : c+1≤20000) (hclong : 9<c+1)
    (a b : (R\U : Finset V))
    (p : (G.induce ((R\U : Finset V) : Set V)).Walk a b)
    (hp : p.IsPath) (hplen : p.length≤8)
    (z : V) (Q : FreshPath G z F 19999)
    (ha : G.Adj x a.val) (hb : G.Adj b.val (Q.f 0)) :
    ∃ P : FreshPath G x (H\U) c, (univ.image P.f∩R).card≤9 := by
  classical
  let j := p.length+1
  let f : Fin (c+1) → V := fun i =>
    if h : i.val<j then (p.getVert i.val).val else Q.f ⟨i.val-j,by omega⟩
  have hfirst : ∀ i : Fin (c+1), i.val<j → f i=(p.getVert i.val).val := by
    intro i hi
    simp [f,hi]
  have hlast : ∀ i : Fin (c+1), j ≤ i.val → f i=Q.f ⟨i.val-j,by omega⟩ := by
    intro i hi
    simp [f,not_lt.mpr hi]
  have hfR : ∀ i : Fin (c+1), i.val<j → f i∈R\U := by
    intro i hi
    rw [hfirst i hi]
    exact (p.getVert i.val).property
  have hfF : ∀ i : Fin (c+1), j ≤ i.val → f i∈F := by
    intro i hi
    rw [hlast i hi]
    exact Q.mem _
  have hFR : ∀ v∈F,v∉R := fun v hv hr =>
    (Finset.mem_sdiff.mp (hF hv)).2 (Finset.mem_union_right _ hr)
  have hpinj : Function.Injective f := by
    intro i l he
    by_cases hi : i.val<j <;> by_cases hl : l.val<j
    · rw [hfirst i hi,hfirst l hl] at he
      apply Fin.ext
      exact hp.getVert_injOn (by dsimp [j] at hi; exact Nat.le_of_lt_succ hi)
        (by dsimp [j] at hl; exact Nat.le_of_lt_succ hl) (Subtype.ext he)
    · exact False.elim (hFR (f l) (hfF l (by omega)) (he ▸ (Finset.mem_sdiff.mp (hfR i hi)).1))
    · exact False.elim (hFR (f i) (hfF i (by omega)) (he.symm ▸ (Finset.mem_sdiff.mp (hfR l hl)).1))
    · rw [hlast i (by omega),hlast l (by omega)] at he
      have h := congrArg Fin.val (Q.inj he)
      apply Fin.ext
      change i.val-j=l.val-j at h
      omega
  have hfmem : ∀ i, f i∈H\U := by
    intro i
    by_cases hi : i.val<j
    · have hh := Finset.mem_sdiff.mp (hfR i hi)
      exact Finset.mem_sdiff.mpr ⟨hRH hh.1,hh.2⟩
    · have hh := Finset.mem_sdiff.mp (hF (hfF i (by omega)))
      exact Finset.mem_sdiff.mpr ⟨hh.1,fun hu => hh.2 (Finset.mem_union_left _ hu)⟩
  have hffirst : G.Adj x (f 0) := by
    rw [hfirst 0 (by dsimp [j]; simp)]
    simpa using ha
  have hfnext : ∀ i : Fin c, G.Adj (f i.castSucc) (f i.succ) := by
    intro i
    have hi : i.castSucc.val=i.val := rfl
    have hi' : i.succ.val=i.val+1 := rfl
    by_cases h1 : i.val+1<j
    · rw [hfirst _ (by omega),hfirst _ (by omega)]
      exact p.adj_getVert_succ (by dsimp [j] at h1; omega)
    · by_cases h2 : i.val<j
      · rw [hfirst _ (by omega),hlast _ (by omega)]
        have he : i.val=p.length := by dsimp [j] at *; omega
        have he' : (⟨i.succ.val-j,by omega⟩ : Fin 20000)=0 := by apply Fin.ext; simp; omega
        simp only [hi,he,SimpleGraph.Walk.getVert_length,he']
        exact hb
      · rw [hlast _ (by omega),hlast _ (by omega)]
        let l : Fin 19999 := ⟨i.val-j,by omega⟩
        convert Q.next l using 2 <;> apply Fin.ext <;> simp [l] <;> omega
  let P : FreshPath G x (H\U) c := ⟨f,hpinj,hfmem,hffirst,hfnext⟩
  refine ⟨P,?_⟩
  let A := (univ : Finset (Fin (c+1))).filter (fun i => i.val<j)
  have hsub : univ.image P.f∩R⊆A.image f := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hv).1
    change f i∈A.image f
    have hi : i.val<j := by
      by_contra! hn
      exact hFR (f i) (hfF i hn) (Finset.mem_inter.mp hv).2
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  have hAc : A.card≤j := by
    let g : Fin (c+1) → Fin j := fun i => if h : i.val<j then ⟨i.val,h⟩ else ⟨0,by dsimp [j]; omega⟩
    have hinj : Set.InjOn g (A : Set (Fin (c+1))) := by
      intro i hi l hl he
      change i∈A at hi
      change l∈A at hl
      have hi' := (Finset.mem_filter.mp hi).2
      have hl' := (Finset.mem_filter.mp hl).2
      apply Fin.ext
      have hh := congrArg Fin.val he
      simpa [g,hi',hl'] using hh
    have hh := Finset.card_le_univ (A.image g)
    rw [Finset.card_image_of_injOn hinj,Fintype.card_fin] at hh
    exact hh
  have hcard := Finset.card_le_card hsub
  have himage := Finset.card_image_le (s:=A) (f:=f)
  dsimp [j] at hAc
  omega

/-- The replacement for the Woodall block host. Every root can access a
fresh path of any requested size up to 20000, paying at most nine reservoir
vertices regardless of the path length. -/
theorem fresh_path_residual (G : SimpleGraph V) (L J R U : Finset V) (k : Nat)
    (hV : Fintype.card V=2*k) (hL : L.card=k)
    (hdeg : ∀ v∈L, (neighbors G v).card=k)
    (hJ : J⊆L) (hJsize : 9999*k≤10000*J.card)
    (hU : 1500000*U.card≤1000001*k) (hR : R⊆J) (hRc : R.card=J.card/25)
    (hk : 4000000≤k)
    (hRmin : ∀ v∈J,29*R.card≤100*cutDegree G R v)
    (hRlo : ∀ v∈J∪usableLow G L J,3*R.card≤100*cutDegree G R v)
    (hRd : 325*R.card*R.card≤1000*edgeCount (G.induce (R : Set V)))
    (hbudget : (U∩R).card+9≤R.card/50)
    (x : V) (hx : x∈J∪usableLow G L J) (c : Nat) (hc : c+1≤20000) :
    ∃ P : FreshPath G x ((J∪usableLow G L J)\U) c, (univ.image P.f∩R).card≤9 := by
  classical
  let H := J∪usableLow G L J
  let K := R\U
  have hRH : R⊆H := hR.trans Finset.subset_union_left
  have hRpos : 0<R.card := by omega
  have hminH : ∀ v∈H,R.card/50≤cutDegree G R v := by
    intro v hv
    have hh := hRlo v hv
    omega
  by_cases hs : c+1≤9
  · obtain ⟨Q⟩ := reserve_path G H R U hRH (R.card/50) hminH x hx c (by omega)
    let P : FreshPath G x (H\U) c :=
      ⟨Q.f,Q.inj,fun i => Finset.mem_sdiff.mpr ⟨hRH (Finset.mem_sdiff.mp (Q.mem i)).1,(Finset.mem_sdiff.mp (Q.mem i)).2⟩,Q.first,Q.next⟩
    refine ⟨P,?_⟩
    have hh := Finset.card_le_card (Finset.inter_subset_left (s₁:=univ.image P.f) (s₂:=R))
    rw [Finset.card_image_of_injective _ P.inj,Finset.card_univ,Fintype.card_fin] at hh
    omega
  · let F := H\(U∪R)
    obtain ⟨hFn,hFe⟩ := residual_dense G L J U R k hV hL hdeg hJ hJsize hU (le_of_eq hRc) hk
    obtain ⟨z,⟨Q⟩⟩ := long_bare_path G F 20000 (by decide) hFn hFe
    have hQ0 : Q.f 0∈H := (Finset.mem_sdiff.mp (Q.mem 0)).1
    obtain ⟨A⟩ := reserve_path G H R U hRH (R.card/50) hminH x hx 0 (by omega)
    obtain ⟨B⟩ := reserve_path G H R U hRH (R.card/50) hminH (Q.f 0) hQ0 0 (by omega)
    let a : (K : Set V) := ⟨A.f 0,A.mem 0⟩
    let b : (K : Set V) := ⟨B.f 0,B.mem 0⟩
    obtain ⟨hconn,hmin⟩ := robust_reserve G R U hRpos (by omega) (fun v hv => hRmin v (hR hv)) hRd
    obtain ⟨p,hp,hplen⟩ := reserve_short_walk G R K hRpos Finset.sdiff_subset hconn hmin a b
    exact join_paths G H R U F hRH Finset.Subset.rfl x c hc (by omega) a b p hp hplen z Q A.first B.first.symm

#print axioms fresh_path_residual
end Erdos580
