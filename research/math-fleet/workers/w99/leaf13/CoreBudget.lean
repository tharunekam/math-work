/- The arithmetic used to pass from the odd residual branch to the two
   three-adic exclusions in the restored search context. -/
namespace MathFleet.W99

private theorem seed_three (j : Nat) : 3 ∣ 2 ^ (2 * j + 1) + 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
      obtain ⟨v, hv⟩ := ih
      have he : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      rw [he, Nat.pow_add]
      change 3 ∣ 2 ^ (2 * j + 1) * 4 + 1
      exact ⟨4 * v - 1, by omega⟩

theorem branch_budget {a u : Nat} (hbig : 2 ^ 80 < a) (hmod : a % 6 = 1)
    (budget : ¬ 3 ^ 8 ∣ (2 ^ a + 1) * u) :
    256 ≤ a ∧ a % 2 = 1 ∧ (¬ 3 ^ 7 ∣ u) ∧ (¬ 3 ^ 8 ∣ u) := by
  have decomp : a = 2 * (3 * (a / 6)) + 1 := by omega
  have hs : 3 ∣ 2 ^ a + 1 := by
    simpa only [← decomp] using seed_three (3 * (a / 6))
  have no7 : ¬ 3 ^ 7 ∣ u := by
    intro h7
    apply budget
    change 3 * 3 ^ 7 ∣ (2 ^ a + 1) * u
    exact Nat.mul_dvd_mul hs h7
  exact ⟨Nat.le_trans (by decide : 256 ≤ 2 ^ 80) (Nat.le_of_lt hbig),
    by omega, no7, fun h8 => no7 (Nat.dvd_trans (by decide : (3 : Nat) ^ 7 ∣ 3 ^ 8) h8)⟩

end MathFleet.W99

#print axioms MathFleet.W99.branch_budget
