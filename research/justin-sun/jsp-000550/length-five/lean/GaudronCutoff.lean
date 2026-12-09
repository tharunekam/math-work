import Init
/-! Finite constants used after applying the archimedean logarithm theorem.
    No analytic theorem or full Erdős conjecture is asserted in this file. -/
namespace JSP000550.GaudronCutoff
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
set_option maxHeartbeats 10000000

def K : Nat := 160^1664 * 100 * (1 + 5 * 10000 * 42)^7

theorem multiplier : K < 10^3720 := by decide
theorem logarithm_envelope :
    7 + 18000*(10:Nat)^3720 + 5*10^3720*9400 + 1 < 10^3725 := by decide
theorem row_envelope :
    (64:Nat)^2 * (1+10^3725) < (10^1866)^2 := by decide
theorem small_lattice : 12*(10:Nat)^25 < 2^109 := by decide
theorem small_center : 28*(2:Nat)^384 < (10^25)*(10^47)^2 := by decide
theorem integral_cap :
    ∀ B A S : Nat, 0 < B → A ≤ 7*B^2 → S ≤ 2*(8*B)^2 → A+S < (12*B)^2 := by
  intro B A S h ha hs
  have hpos : 0 < B^2 := Nat.pow_pos h
  have hsum := Nat.add_le_add ha hs
  simp only [Nat.mul_pow] at hsum ⊢
  omega
#print axioms multiplier
#print axioms logarithm_envelope
#print axioms row_envelope
#print axioms small_lattice
#print axioms small_center
#print axioms integral_cap
end JSP000550.GaudronCutoff
