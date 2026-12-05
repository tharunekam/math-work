import Mathlib

/- Detached numerical certificate candidate. Not checked by the pinned toolchain.
   These certify only the constants used in RESEARCH.md, not its full theorem. -/
namespace W47TwoSpoke

theorem singletonLarge : (13 : ℕ)^42 ≤ 33^6 * 8^42 := by decide

theorem matchingEdge : (13 : ℕ)^294 ≤ 153^32 * 8^294 := by decide

theorem nestedTwo : (13 : ℕ)^120 * 5^11 ≤ 1078^11 * 8^120 := by decide

theorem nestedThree : (13 : ℕ)^300 * 50^17 ≤ 332367^17 * 8^300 := by decide

theorem nestedFour : (13 : ℕ)^150 ≤ 230496^6 * 8^150 := by decide

theorem nestedBudget : (3/7 : ℚ) + 11/40 + 17/100 + 3/25 = 1391/1400 := by norm_num

theorem nestedSubunit : (1391/1400 : ℚ) < 1 := by norm_num

theorem cycleBudget : (3/32 : ℚ) < (1 - 3/16)^2 * (1/3) * (1 - 1/3)^2 := by norm_num

end W47TwoSpoke
