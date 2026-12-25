import Erdos580.LeafSensitive
namespace Erdos580
set_option maxHeartbeats 1000000

/-- Daniel Amigo's published numerical sufficient condition (SIZE_BOUND.md).
This encodes the published range, not a claim about the scope of his repository. -/
def DanielRange (k m : Nat) : Prop :=
  m ≤ 12 ∨ (7 ≤ m ∧ 8*k*m < 4*k*(k+9)+(m-2)*(m-6))

/-- At all k ≥ 15 our verified uniform numerical range includes the
published quadratic range and the separate order-12 range. -/
theorem daniel_range_included (k m : Nat) (hk : 15 ≤ k) (hmk : m ≤ k)
    (hd : DanielRange k m) : 3*m ≤ 2*k+7 := by
  rcases hd with h | ⟨hm,hq⟩
  · omega
  · by_contra h
    have hx : 2*k+8 ≤ 3*m := by omega
    have hm2 : m-2+2=m := by omega
    have hm6 : m-6+6=m := by omega
    have hmq : (m-2)*(m-6)+8*m = m*m+12 := by
      have h1 := congrArg (fun t : Nat => t*(m-6)) hm2
      have h2 := congrArg (fun t : Nat => t*m) hm6
      simp only [Nat.add_mul] at h1 h2
      nlinarith only [h1,h2,hm6]
    have h1 := Nat.mul_le_mul_right (8*k- m) hx
    have h2 := Nat.mul_le_mul_right (2*k+8) hmk
    have h3 : 8*k-m+m=8*k := by omega
    -- The quadratic difference is decreasing for m ≤ k; evaluate at
    -- the first integer outside the verified two-thirds range.
    have hxi : (2 : Int)*k+8 ≤ 3*(m : Int) := by exact_mod_cast hx
    have hmki : (m : Int) ≤ k := by exact_mod_cast hmk
    have hki : (15 : Int) ≤ k := by exact_mod_cast hk
    have hqi : (8 : Int)*k*m < 4*(k : Int)*(k+9)+(m : Int)*(m : Int)-8*(m : Int)+12 := by
      have hh : (8 : Int)*k*m < 4*(k : Int)*(k+9)+((m-2)*(m-6) : Nat) := by exact_mod_cast hq
      have he : ((m-2)*(m-6) : Nat) + (8 : Int)*m = (m : Int)*m+12 := by exact_mod_cast hmq
      linarith
    have hanti : (0 : Int) ≤ (3*(m : Int)-2*k-8)*(22*(k : Int)-3*m+16) :=
      mul_nonneg (by linarith) (by linarith)
    have hneg : 0 ≤ (k : Int)*(8*(k : Int)-116) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [hqi,hanti,hneg,hki,hmki]

/-- Strict containment of ranges at every k ≥ 40, witnessed by floor(2k/3). -/
theorem daniel_range_strict_witness (k : Nat) (hk : 40 ≤ k) :
    let m := (2*k)/3
    1 ≤ m ∧ m ≤ k ∧ 3*m ≤ 2*k+7 ∧ ¬ DanielRange k m := by
  dsimp
  let m := (2*k)/3
  have hm : 13 ≤ m := by dsimp [m]; omega
  have hlo : 2*k-2 ≤ 3*m := by dsimp [m]; omega
  have hhi : 3*m ≤ 2*k := by dsimp [m]; omega
  have hmk : m ≤ k := by omega
  refine ⟨by omega,hmk,by omega,?_⟩
  rintro (h | ⟨h7,hq⟩)
  · omega
  · have hqi : (8 : Int)*k*m < 4*(k : Int)*(k+9)+((m-2)*(m-6) : Nat) := by exact_mod_cast hq
    have he : (((m-2)*(m-6) : Nat) : Int) = ((m : Int)-2)*((m : Int)-6) := by
      rw [Nat.cast_mul,Nat.cast_sub (by omega : 2 ≤ m),Nat.cast_sub (by omega : 6 ≤ m)]
      norm_num
    rw [he] at hqi
    have hxi : 2*(k : Int)-2 ≤ 3*(m : Int) := by omega
    have hmki : (m : Int) ≤ k := by exact_mod_cast hmk
    have hki : (40 : Int) ≤ k := by exact_mod_cast hk
    have hanti : (0 : Int) ≤ (3*(m : Int)-2*k+2)*(22*(k : Int)-3*m+26) :=
      mul_nonneg (by linarith) (by linarith)
    have hneg : (0 : Int) ≤ ((k : Int)-40)*(8*(k : Int)+4) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hqi,hanti,hneg,hki,hmki]

#print axioms daniel_range_included
#print axioms daniel_range_strict_witness
end Erdos580
