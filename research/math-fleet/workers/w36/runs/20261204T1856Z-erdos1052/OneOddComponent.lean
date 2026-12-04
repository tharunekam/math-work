import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

/-! The full balance equation with exactly one odd component has only (a,q)=(1,3). -/

namespace UnitaryPerfectResearch

theorem one_odd_component_balance (a q : ℕ) (ha : 0 < a) (hq : Odd q)
    (h : (2 ^ a + 1) * (q + 1) = 2 ^ (a + 1) * q) :
    a = 1 ∧ q = 3 := by
  obtain ⟨k, rfl⟩ := hq
  rw [pow_succ] at h
  have hp : 0 < (2 : ℕ) ^ a := pow_pos (by decide) _
  have hdiv : 2 ∣ (2 : ℕ) ^ a := dvd_pow_self _ (Nat.ne_of_gt ha)
  have hb : 2 ≤ (2 : ℕ) ^ a := Nat.le_of_dvd hp hdiv
  have heq : 2 ^ a * k = k + 1 := by nlinarith [h]
  have hk_le : k ≤ 1 := by nlinarith [Nat.mul_le_mul_right k hb]
  have hk_ne : k ≠ 0 := by
    intro hk
    simp [hk] at heq
  have hk : k = 1 := by omega
  subst k
  have hb2 : (2 : ℕ) ^ a = 2 ^ 1 := by simpa using heq
  constructor
  · exact (Nat.pow_right_inj (by decide : 1 < (2 : ℕ))).mp hb2
  · decide

end UnitaryPerfectResearch

#print axioms UnitaryPerfectResearch.one_odd_component_balance
