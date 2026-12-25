import Erdos580.GraphSampling
import Mathlib.Data.Nat.Choose.Bounds

namespace Erdos580
open Finset
open scoped BigOperators
set_option maxHeartbeats 5000000
set_option maxRecDepth 2000
set_option linter.unusedSectionVars false
variable {V : Type} [Fintype V] [DecidableEq V]

theorem exp_neg_le_factorial_div_pow (x : ℝ) (hx : 0<x) (n : Nat) :
    Real.exp (-x) ≤ (n.factorial:ℝ)/x^n := by
  rw [Real.exp_neg]
  have h := Real.sum_le_exp_of_nonneg hx.le (n+1)
  have hn : x^n/(n.factorial:ℝ) ≤ ∑ i ∈ Finset.range (n+1), x^i/i.factorial := by
    apply Finset.single_le_sum (f:=fun i : Nat => x^i/(i.factorial:ℝ)) (fun i hi => by positivity)
    simp
  have hpow : 0 < x^n := by positivity
  have hf : (0:ℝ) < n.factorial := by positivity
  apply (le_div_iff₀ hpow).mpr
  have h' := (div_le_iff₀ hf).mp (hn.trans h)
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos x)).mpr
  simpa [mul_comm] using h'

theorem linear_exp_bound (N x C L : ℝ) (hN : 0≤N) (hC : 0≤C)
    (hL : 0<L) (hx : L≤x) (hNx : N≤C*x) (n : Nat) :
    N * Real.exp (-x) ≤ C*((n+1).factorial:ℝ)/L^n := by
  have hx' : 0<x := by linarith
  calc
    _ ≤ N*((n+1).factorial/x^(n+1)) := mul_le_mul_of_nonneg_left (exp_neg_le_factorial_div_pow x hx' _) hN
    _ ≤ (C*x)*((n+1).factorial/x^(n+1)) := mul_le_mul_of_nonneg_right hNx (by positivity)
    _ = C*((n+1).factorial:ℝ)/x^n := by rw [pow_succ]; field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact pow_le_pow_left₀ hL.le hx n

/-- One reservoir, with a uniform additive loss of two percentage points. -/
theorem reserve_degree_tail (G : SimpleGraph V) (J : Finset V) (v : V)
    (s : Nat) (hs : 0<s) (hsJ : s≤J.card) (q : ℝ)
    (hdeg : (q+2/100)*J.card ≤ cutDegree G J v) :
    sampleAvg J s (fun A => if (cutDegree G A v:ℝ) ≤ q*s then 1 else 0) ≤
      Real.exp (-(58/100000)*(s:ℝ)) := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n,s=n+1 := ⟨s-1,by omega⟩
  let F := fun A => (cutDegree G A v:ℝ)
  have hmean := cutDegree_mean G J v n hsJ
  have hN : (J.card:ℝ) > 0 := by exact_mod_cast (show 0<J.card by omega)
  have hmu : (q+2/100)*(n+1) ≤ sampleAvg J (n+1) F := by
    rw [show sampleAvg J (n+1) F = _ from hmean]
    have haux : q+2/100 ≤ (cutDegree G J v:ℝ)/J.card :=
      (le_div_iff₀ hN).mpr hdeg
    have h := mul_le_mul_of_nonneg_left haux (show (0:ℝ) ≤ n+1 by positivity)
    convert h using 1 <;> ring
  have ht := sample_lower_tail J (n+1) F 1 (4/100) ((2/100)*(n+1))
    (by norm_num) (by norm_num) (by norm_num) hsJ (cutDegree_lip G J v (n+1))
  have hmono : sampleAvg J (n+1) (fun A => if F A ≤ q*(n+1:ℝ) then 1 else 0) ≤
      sampleAvg J (n+1) (fun A => if F A ≤ sampleAvg J (n+1) F-(2/100)*(n+1) then 1 else 0) := by
    apply favg_mono
    intro A hA
    split_ifs <;> linarith
  unfold sampleAvg at hmono
  rw [favg_indicator] at hmono
  rw [favg_indicator] at hmono
  have h := hmono.trans ht
  have h' : sampleAvg J (n+1) (fun A => if F A ≤ q*(n+1:ℝ) then 1 else 0) ≤
      Real.exp ((53/400)*((n+1:Nat):ℝ)*(4/100)^2*1^2-(4/100)*((2/100)*(n+1))) := by
    unfold sampleAvg
    rw [favg_indicator]
    simpa only [Finset.card_powersetCard] using h
  push_cast
  apply h'.trans
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith

theorem reserve_density_tail (G : SimpleGraph V) (J : Finset V) (s : Nat)
    (hs : 159984≤s) (hsJ : s≤J.card)
    (hdens : 332*J.card*J.card ≤ 1000*edgeCount (G.induce (J : Set V))) :
    sampleAvg J s (fun A => if (edgeCount (G.induce (A : Set V)):ℝ) ≤ (325/1000)*(s:ℝ)^2 then 1 else 0) ≤
      1/4 := by
  classical
  obtain ⟨n,rfl⟩ : ∃ n,s=n+2 := ⟨s-2,by omega⟩
  let F := fun (A : Finset V) => (edgeCount (G.induce (A : Set V)):ℝ)
  have hmean := edgeCount_mean G J n hsJ
  have hN : (J.card:ℝ) ≥ 159984 := by exact_mod_cast (show 159984 ≤ J.card by omega)
  have hn : (n:ℝ)+2 ≥ 159984 := by exact_mod_cast hs
  have hNpos : 0 < (J.card:ℝ)*((J.card:ℝ)-1) := by apply mul_pos (by linarith) (by linarith)
  have hdens' : (332:ℝ)*J.card*J.card ≤ 1000*F J := by dsimp [F]; exact_mod_cast hdens
  have hm1 : (332/1000:ℝ) ≤ F J / (J.card*((J.card:ℝ)-1)) := by
    apply (le_div_iff₀ hNpos).mpr
    linarith only [hdens',hN]
  have hm2 : (331/1000:ℝ)*(n+2)^2 ≤ (332/1000:ℝ)*(n+2)*(n+1) := by
    nlinarith only [mul_nonneg (show (0:ℝ) ≤ n+2 by positivity) (show (0:ℝ) ≤ n+2-332 by linarith only [hn])]
  have hmu : (331/1000:ℝ)*(n+2)^2 ≤ sampleAvg J (n+2) F := by
    rw [show sampleAvg J (n+2) F = _ from hmean]
    calc
      _ ≤ (332/1000:ℝ)*(n+2)*(n+1) := hm2
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left hm1 (show (0:ℝ) ≤ (n+2)*(n+1) by positivity)
        convert h using 1 <;> ring
  have htp : (1/(50*(n+2:ℝ)))*(n+2) ≤ 1/8 := by
    have hp : (n:ℝ)+2 ≠ 0 := by positivity
    have heq : (1/(50*(n+2:ℝ)))*(n+2) = 1/50 := by field_simp
    rw [heq]
    norm_num
  have ht := sample_lower_tail J (n+2) F (n+2) (1/(50*(n+2))) ((6/1000)*(n+2)^2)
    (by positivity) (by positivity) htp hsJ (by simpa [F] using edgeCount_lip G J (n+2))
  have hmono : sampleAvg J (n+2) (fun A => if F A ≤ (325/1000)*(n+2:ℝ)^2 then 1 else 0) ≤
      sampleAvg J (n+2) (fun A => if F A ≤ sampleAvg J (n+2) F-(6/1000)*(n+2)^2 then 1 else 0) := by
    apply favg_mono
    intro A hA
    split_ifs <;> linarith
  unfold sampleAvg at hmono
  rw [favg_indicator] at hmono
  rw [favg_indicator] at hmono
  have h := hmono.trans ht
  have h' : sampleAvg J (n+2) (fun A => if F A ≤ (325/1000)*(n+2:ℝ)^2 then 1 else 0) ≤
    Real.exp ((53/400)*((n+2:Nat):ℝ)*(1/(50*(n+2:ℝ)))^2*(n+2)^2-(1/(50*(n+2:ℝ)))*((6/1000)*(n+2)^2)) := by
    unfold sampleAvg
    rw [favg_indicator]
    simpa only [Finset.card_powersetCard] using h
  push_cast
  apply h'.trans
  have he : Real.exp ((53/400)*((n+2:Nat):ℝ)*(1/(50*(n+2:ℝ)))^2*(n+2)^2-(1/(50*(n+2:ℝ)))*((6/1000)*(n+2)^2)) ≤ Real.exp (-9) := by
    apply Real.exp_le_exp.mpr
    push_cast
    have hp : (n:ℝ)+2 ≠ 0 := by positivity
    have heq : (53/400:ℝ)*((n:ℝ)+2)*(1/(50*(n+2)))^2*(n+2)^2-(1/(50*(n+2)))*((6/1000)*(n+2)^2) = -(67/1000000)*(n+2) := by field_simp; ring
    rw [heq]
    linarith only [hn]
  exact he.trans ((exp_neg_le_factorial_div_pow 9 (by norm_num) 4).trans (by norm_num [Nat.factorial]))

/-- A single sample works for every admissible vertex simultaneously. -/
theorem reserve_exists (G : SimpleGraph V) (J H : Finset V) (k : Nat)
    (hV : Fintype.card V = 2*k) (hk : 4000000≤k) (hJk : J.card≤k)
    (hJ : 9999*k≤10000*J.card) (hJH : J ⊆ H)
    (hmin : ∀ v ∈ J, 31*J.card≤100*cutDegree G J v)
    (hlo : ∀ v ∈ H, 5*J.card≤100*cutDegree G J v)
    (hdens : 332*J.card*J.card≤1000*edgeCount (G.induce (J : Set V))) :
    ∃ R ⊆ J, R.card=J.card/25 ∧
      (∀ v ∈ J, 29*R.card≤100*cutDegree G R v) ∧
      (∀ v ∈ H, 3*R.card≤100*cutDegree G R v) ∧
      325*R.card*R.card≤1000*edgeCount (G.induce (R : Set V)) := by
  classical
  let s := J.card/25
  have hs : 159984≤s := by dsimp [s]; omega
  have hsJ : s≤J.card := by dsimp [s]; omega
  have hks : 2*k≤52*s := by dsimp [s]; omega
  let D := J.powersetCard s
  have hD : D.Nonempty := by
    obtain ⟨A,hA,hAc⟩ := Finset.exists_subset_card_eq hsJ
    exact ⟨A,Finset.mem_powersetCard.mpr ⟨hA,hAc⟩⟩
  let p := fun v : V => if v∈J then (29/100:ℝ) else (3/100:ℝ)
  let b := fun (A : Finset V) v => if (cutDegree G A v:ℝ) ≤ p v*s then (1:ℝ) else 0
  let d := fun (A : Finset V) => if (edgeCount (G.induce (A : Set V)):ℝ) ≤ (325/1000)*(s:ℝ)^2 then (1:ℝ) else 0
  have hb : ∀ v ∈ H, favg D (fun A => b A v) ≤ Real.exp (-(58/100000)*(s:ℝ)) := by
    intro v hv
    apply reserve_degree_tail G J v s (by omega) hsJ
    by_cases h : v∈J
    · have hh : (31:ℝ)*J.card≤100*cutDegree G J v := by exact_mod_cast hmin v h
      simp [p,h]
      linarith
    · have hh : (5:ℝ)*J.card≤100*cutDegree G J v := by exact_mod_cast hlo v hv
      simp [p,h]
      linarith
  have hd : favg D d ≤ 1/4 := reserve_density_tail G J s hs hsJ hdens
  let score := fun A : Finset V => (∑ v ∈ H, b A v) + d A
  have hscore : favg D score < 1 := by
    dsimp only [score]
    rw [favg_add,favg_sum]
    have hb' : (∑ v ∈ H, favg D (fun A => b A v)) ≤ (2*(k:ℝ))*Real.exp (-(58/100000)*(s:ℝ)) := by
      calc
        _ ≤ ∑ _ ∈ H, Real.exp (-(58/100000)*(s:ℝ)) := Finset.sum_le_sum hb
        _ = (H.card:ℝ)*Real.exp (-(58/100000)*(s:ℝ)) := by simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          have hh := Finset.card_le_univ H
          rw [hV] at hh
          exact_mod_cast hh
    have hs' : (159984:ℝ)≤s := by exact_mod_cast hs
    have hk' : 2*(k:ℝ)≤52*s := by exact_mod_cast hks
    have he := linear_exp_bound (2*k) ((58/100000)*s) (5200000/58) 90
      (by positivity) (by norm_num) (by norm_num) (by linarith) (by linarith) 7
    norm_num [Nat.factorial] at he
    have hsmall : (2*(k:ℝ))*Real.exp (-(58/100000)*(s:ℝ)) ≤ 1/4 := by
      have hh : (2*(k:ℝ))*Real.exp (-(58/100000)*(s:ℝ)) ≤ 5824/77058945 := by
        convert he using 3 <;> norm_num
      exact hh.trans (by norm_num)
    linarith [hb'.trans hsmall]
  obtain ⟨R,hR,hr⟩ : ∃ R∈D, score R<1 := by
    by_contra! h
    have hh := const_le_favg D hD score 1 h
    linarith
  have hRmem := Finset.mem_powersetCard.mp hR
  have hbnon : ∀ v, 0≤b R v := by intro v; dsimp [b]; split_ifs <;> norm_num
  have hdnon : 0≤d R := by dsimp [d]; split_ifs <;> norm_num
  have hgood : ∀ v∈H, p v*s < (cutDegree G R v:ℝ) := by
    intro v hv
    by_contra! hh
    have he : b R v=1 := by simp [b,hh]
    have hsingle := Finset.single_le_sum (f:=b R) (fun x hx => hbnon x) hv
    rw [he] at hsingle
    dsimp [score] at hr
    linarith
  refine ⟨R,hRmem.1,hRmem.2,?_,?_,?_⟩
  · intro v hv
    have hh := hgood v (hJH hv)
    rw [hRmem.2]
    simp [p,hv] at hh
    have h' : (29:ℝ)*s ≤ 100*cutDegree G R v := by linarith
    exact_mod_cast h'
  · intro v hv
    have hh := hgood v hv
    rw [hRmem.2]
    have h' : (3:ℝ)*s ≤ 100*cutDegree G R v := by
      by_cases h : v∈J <;> simp [p,h] at hh <;> linarith [show (0:ℝ)≤s by positivity]
    exact_mod_cast h'
  · rw [hRmem.2]
    by_contra! hh
    have hh' : (1000:ℝ)*edgeCount (G.induce (R : Set V)) < 325*s*s := by exact_mod_cast hh
    have he : d R=1 := by
      dsimp [d]
      rw [if_pos]
      nlinarith
    have hsum := Finset.sum_nonneg (s:=H) (fun v hv => hbnon v)
    dsimp [score] at hr
    linarith
#print axioms reserve_exists
end Erdos580
