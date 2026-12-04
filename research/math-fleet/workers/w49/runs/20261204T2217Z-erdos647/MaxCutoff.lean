import FormalConjectures.ErdosProblems.«647»

/-! Size obstruction for certificates requiring every integer through D to divide n. -/

namespace W49.MaxCutoff

/-- A positive multiple of every integer up to D that lies at most (D+1)²
must be at most 24. The bound is attained by n=24 and D=4. -/
theorem le_twenty_four {n D : ℕ} (hn : 0 < n)
    (all_dvd : ∀ d : ℕ, 0 < d → d ≤ D → d ∣ n) (small : n ≤ (D+1)^2) :
    n ≤ 24 := by
  by_cases low : D ≤ 3
  · exact small.trans ((Nat.pow_le_pow_left (show D+1 ≤ 4 by omega) 2).trans (by decide))
  by_cases four : D = 4
  · subst D
    have div := all_dvd 4 (by decide) (by decide)
    norm_num at small
    omega
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, D = k+5 := ⟨D-5, by omega⟩
  have cop : Nat.Coprime (k+4) (k+5) := by
    change Nat.Coprime (k+4) ((k+4)+1)
    exact Nat.coprime_self_add_right.mpr (by simp)
  obtain ⟨t, mul⟩ := cop.mul_dvd_of_dvd_of_dvd
    (all_dvd (k+4) (by omega) (by omega)) (all_dvd (k+5) (by omega) le_rfl)
  have twice : (k+5+1)^2 < 2*((k+4)*(k+5)) := by
    nlinarith only [Nat.zero_le k, Nat.zero_le (k*k)]
  have tn : t ≠ 0 := by
    intro hz
    simp [hz] at mul
    omega
  have tone : t = 1 := by
    by_contra ne
    have ge : 2 ≤ t := by omega
    have lower := Nat.mul_le_mul_left ((k+4)*(k+5)) ge
    rw [← mul] at lower
    omega
  rw [tone, Nat.mul_one] at mul
  have hd : k+3 ∣ (k+3)*(k+6)+2 := by
    rw [show (k+3)*(k+6)+2 = (k+4)*(k+5) by ring, ← mul]
    exact all_dvd (k+3) (by omega) (by omega)
  have impossible : k+3 ∣ 2 := (Nat.dvd_add_right (Nat.dvd_mul_right (k+3) (k+6))).mp hd
  have bound := Nat.le_of_dvd (by decide : 0 < 2) impossible
  omega

/-- The largest endpoint admitted by the cutoff test is attained with cutoff four. -/
theorem attained : (∀ d : ℕ, 0 < d → d ≤ 4 → d ∣ 24) ∧ 24 ≤ (4+1 : ℕ)^2 := by
  constructor
  · intro d hd hlo
    interval_cases d <;> decide
  · decide

#print axioms W49.MaxCutoff.le_twenty_four
#print axioms W49.MaxCutoff.attained

end W49.MaxCutoff
