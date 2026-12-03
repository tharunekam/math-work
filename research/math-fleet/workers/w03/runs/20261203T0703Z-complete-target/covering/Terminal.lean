import Mathlib.Data.Int.ModEq

namespace OMA.Covering

/-- At high divisibility take the index of the terminal class from the residue modulo q. -/
theorem terminalIndex {p q : ℕ} (hq : 0 < q) (z : ℤ)
    (hz : ((p ^ (q - 1) : ℕ) : ℤ) ∣ z) :
    ∃ i : ℕ, i < q ∧ ((p ^ i : ℕ) : ℤ) ∣ z - 0 ∧ (q : ℤ) ∣ z - (i : ℤ) := by
  obtain ⟨i, hi, hmod⟩ := Int.existsUnique_equiv_nat z (b := (q : ℤ)) (by exact_mod_cast hq)
  have hi' : i < q := by exact_mod_cast hi
  have hpow : p ^ i ∣ p ^ (q - 1) := pow_dvd_pow p (by omega)
  have hpow' : ((p ^ i : ℕ) : ℤ) ∣ ((p ^ (q - 1) : ℕ) : ℤ) := by exact_mod_cast hpow
  exact ⟨i, hi', by simpa using hpow'.trans hz, hmod.dvd⟩

end OMA.Covering
