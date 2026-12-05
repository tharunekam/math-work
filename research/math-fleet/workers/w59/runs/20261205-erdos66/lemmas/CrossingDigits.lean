import Mathlib.Tactic

namespace Erdos66Crossing

/-- The first address with low digit i modulo m and opposite digit j modulo m+1. -/
def address (m i j : ℤ) : ℤ := i + m*(i+j)

theorem address_opposite (m i j : ℤ) : address m i j + j = (m+1)*(i+j) := by
  unfold address
  ring

/-- Carry parameter after writing an ordinary first address as `i + m*t`. -/
theorem crossing_divisibility (m i j t : ℤ) :
    (m+1) ∣ (i+m*t+j) ↔ (m+1) ∣ (i+j-t) := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z-t, by nlinarith only [hz]⟩
  · rintro ⟨z,hz⟩
    exact ⟨z+t, by nlinarith only [hz]⟩

/-- Both representatives lie in one residue interval, so the carry parameter is exact. -/
theorem crossing_parameter {m i j t : ℤ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ m)
    (hs₀ : 0 ≤ i+j) (hs₁ : i+j ≤ m) (h : (m+1) ∣ (i+m*t+j)) : t = i+j := by
  obtain ⟨z,hz⟩ := (crossing_divisibility m i j t).mp h
  have hm : 0 ≤ m+1 := by omega
  have hz₀ : ¬ z ≤ -1 := by
    intro hneg
    have hn : 0 ≤ -1-z := by omega
    nlinarith only [mul_nonneg hm hn, hz, hs₀, ht₁]
  have hz₁ : ¬ 1 ≤ z := by
    intro hpos
    have hp : 0 ≤ z-1 := by omega
    nlinarith only [mul_nonneg hm hp, hz, hs₁, ht₀]
  have : z = 0 := by omega
  rw [this, mul_zero] at hz
  omega

/-- Every mixed hit of the zero row lies in the first half of a full period. -/
theorem address_first_half {m k i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hik : i < k) (hjk : j < k) (hthin : 4*k ≤ m) :
    2 * address m i j < m*(m+1) := by
  have hm : 0 ≤ m := by omega
  have hs : 0 ≤ m-1-2*(i+j) := by omega
  have hlast : 2*i < 2*m := by omega
  unfold address
  nlinarith only [mul_nonneg hm hs, hlast]

end Erdos66Crossing

#print axioms Erdos66Crossing.address_first_half
#print axioms Erdos66Crossing.crossing_parameter
