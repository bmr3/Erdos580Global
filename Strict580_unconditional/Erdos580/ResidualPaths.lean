import Erdos580.GraphSampling
import Erdos580.BlockAssembly

namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]

theorem cutDegree_mono_set (G : SimpleGraph V) {A B : Finset V} (h : A⊆B) (v : V) :
    cutDegree G A v≤cutDegree G B v := by
  unfold cutDegree
  exact Finset.card_le_card (Finset.inter_subset_inter Finset.Subset.rfl h)

theorem cutDegree_delete (G : SimpleGraph V) (A B : Finset V) (v : V) :
    cutDegree G A v≤cutDegree G (A\B) v+(A∩B).card := by
  have h := cutDegree_sdiff_lower G A (A∩B) Finset.inter_subset_left v
  have he : A\(A∩B)=A\B := by ext x; simp
  rwa [he] at h

noncomputable def usableLow (G : SimpleGraph V) (L J : Finset V) : Finset V :=
  Lᶜ.filter (fun v => J.card≤20*cutDegree G J v)

theorem residual_dense (G : SimpleGraph V) (L J U R : Finset V) (k : Nat)
    (hV : Fintype.card V=2*k) (hL : L.card=k)
    (hdeg : ∀ v∈L, (neighbors G v).card=k)
    (hJ : J⊆L) (hJsize : 9999*k≤10000*J.card)
    (hU : 1500000*U.card≤1000001*k) (hR : R.card≤J.card/25)
    (hk : 4000000≤k) :
    let F := (J ∪ usableLow G L J)\(U∪R)
    F.Nonempty ∧ 20000*F.card≤edgeCount (G.induce (F : Set V)) := by
  classical
  let S := usableLow G L J
  let H := J∪S
  let F := H\(U∪R)
  let Q := J\(U∪R)
  let D := L\J
  let E := Lᶜ\S
  have hJk : J.card≤k := (Finset.card_le_card hJ).trans_eq hL
  have hD : D.card+J.card=k := by
    dsimp [D]
    rw [Finset.card_sdiff,Finset.inter_eq_left.mpr hJ,hL]
    omega
  have hEc : E.card≤k := by
    have he := Finset.card_le_card (Finset.sdiff_subset (s:=Lᶜ) (t:=S))
    change E.card≤Lᶜ.card at he
    rw [Finset.card_compl,hV,hL] at he
    omega
  have hQJ : Q⊆J := Finset.sdiff_subset
  have hQF : Q⊆F := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩
  have hQc : Q.card+U.card+R.card≥J.card := by
    have h := Finset.card_sdiff_add_card_inter J (U∪R)
    have hi := Finset.card_le_card (Finset.inter_subset_right (s₁:=J) (s₂:=U∪R))
    have hu := Finset.card_union_le U R
    change Q.card+(J∩(U∪R)).card=J.card at h
    omega
  have hQbig : 29*k≤100*Q.card := by omega
  have hnon : F.Nonempty := Finset.card_pos.mp (by have := Finset.card_le_card hQF; omega)
  have hHE : Hᶜ=D∪E := by
    ext v
    simp only [H,D,E,Finset.mem_compl,Finset.mem_union,Finset.mem_sdiff]
    have hj : v∈J → v∈L := fun hv => hJ hv
    have hs : v∈S → v∉L := fun h => Finset.mem_compl.mp (Finset.mem_filter.mp h).1
    tauto
  have hDE : Disjoint D E := Finset.disjoint_left.mpr (fun v hv hve =>
    Finset.mem_compl.mp (Finset.mem_sdiff.mp hve).1 (Finset.mem_sdiff.mp hv).1)
  have hloss : ∀ v∈Q, k≤cutDegree G F v+cutDegree G E v+U.card+R.card+D.card := by
    intro v hv
    have h := degree_split G H v
    rw [hdeg v (hJ (hQJ hv)),hHE,cutDegree_union_of_disjoint G D E hDE] at h
    have hd := cutDegree_le_card G D v
    have hf := cutDegree_delete G H (U∪R) v
    have hi := Finset.card_le_card (Finset.inter_subset_right (s₁:=H) (s₂:=U∪R))
    have hu := Finset.card_union_le U R
    change cutDegree G H v≤cutDegree G F v+(H∩(U∪R)).card at hf
    omega
  have hQsum : Q.card*k≤(∑ v∈Q,cutDegree G F v)+(∑ v∈Q,cutDegree G E v)+Q.card*(U.card+R.card+D.card) := by
    have h := Finset.sum_le_sum hloss
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h
    nlinarith
  have hFsum : (∑ v∈Q,cutDegree G F v)≤2*edgeCount (G.induce (F : Set V)) := by
    rw [←internal_degree_sum G F]
    exact Finset.sum_le_sum_of_subset_of_nonneg hQF (fun _ _ _ => Nat.zero_le _)
  have hEbound : 20*(∑ v∈Q,cutDegree G E v)≤k*k := by
    rw [cutSum_symm G Q E,Finset.mul_sum]
    calc
      _ ≤ ∑ _ ∈ E,k := Finset.sum_le_sum (fun v hv => by
        have hh := (Finset.mem_sdiff.mp hv).2
        have hn : 20*cutDegree G J v<J.card := by
          by_contra! h
          apply hh
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv).1,h⟩
        have hc := cutDegree_mono_set G hQJ v
        omega)
      _ = E.card*k := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hEc
  have hco : 100*(U.card+R.card+D.card)+29*k≤100*k := by omega
  have hmul := Nat.mul_le_mul_right Q.card hco
  have hmul2 := Nat.mul_le_mul_right (29*k) hQbig
  have hFcard : F.card≤2*k := (Finset.card_le_univ _).trans_eq hV
  have hmulk := Nat.mul_le_mul_right k hk
  refine ⟨hnon,?_⟩
  nlinarith only [hQsum,hFsum,hEbound,hmul,hmul2,hFcard,hmulk]

/-- Repeated deletion of small-degree vertices leaves a nonempty minimum-degree
core whenever the edge count is at least ell times the order. -/
theorem long_bare_path (G : SimpleGraph V) (F : Finset V) (ell : Nat)
    (hell : 0<ell) (hF : F.Nonempty)
    (he : ell*F.card≤edgeCount (G.induce (F : Set V))) :
    ∃ x : V, Nonempty (FreshPath G x F (ell-1)) := by
  classical
  have go : ∀ n : Nat, ∀ A : Finset V, A.card=n → A.Nonempty →
      ell*A.card≤edgeCount (G.induce (A : Set V)) →
      ∃ x : V, Nonempty (FreshPath G x A (ell-1)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hAc hA hAe
      by_cases hmin : ∀ v∈A, ell≤cutDegree G A v
      · obtain ⟨x,hx⟩ := hA
        obtain ⟨P⟩ := reserve_path G A A ∅ Finset.Subset.rfl ell hmin x hx (ell-1) (by simp; omega)
        exact ⟨x,⟨by simpa using P⟩⟩
      · push_neg at hmin
        obtain ⟨v,hv,hd⟩ := hmin
        let B := A.erase v
        have hBsub : B⊆A := Finset.erase_subset _ _
        have hBin : v∉B := Finset.notMem_erase _ _
        have hBA : insert v B=A := Finset.insert_erase hv
        have hBc : B.card+1=A.card := by rw [←hBA,Finset.card_insert_of_notMem hBin]
        have hBe : ell*B.card≤edgeCount (G.induce (B : Set V)) := by
          have hi := edgeCount_insert G B v hBin
          rw [hBA] at hi
          have hmono := cutDegree_mono_set G hBsub v
          nlinarith
        have hBn : B.Nonempty := by
          by_contra hn
          have he0 : B=∅ := Finset.not_nonempty_iff_eq_empty.mp hn
          have heA : A={v} := by simpa [he0] using hBA.symm
          have hz : edgeCount (G.induce (A : Set V))=0 := by
            have hh := internal_degree_sum G A
            rw [heA,Finset.sum_singleton] at hh
            have hzero : cutDegree G {v} v=0 := by simp [cutDegree_eq_sum]
            rw [hzero] at hh
            rw [heA]
            omega
          rw [hz] at hAe
          have hpos := Finset.card_pos.mpr hA
          exact (Nat.not_lt_of_ge hAe) (Nat.mul_pos hell hpos)
        obtain ⟨x,⟨P⟩⟩ := ih B.card (by omega) B rfl hBn hBe
        exact ⟨x,⟨⟨P.f,P.inj,fun i => hBsub (P.mem i),P.first,P.next⟩⟩⟩
  exact go _ F rfl hF he

#print axioms residual_dense
#print axioms long_bare_path
end Erdos580
