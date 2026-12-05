module
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Int.ModEq
public section

namespace Erdos132.DyadicCongruence

/-- Beyond the last nonzero binary digit needed by two integer norms,
congruence preserves their 2-adic order, even with different magnitudes. -/
theorem same_grade {a b : ℤ} {depth : ℕ} (eq : a ≡ b [ZMOD (2 : ℤ)^depth])
    (visible : ¬ (2 : ℤ)^depth ∣ a) : padicValInt 2 a = padicValInt 2 b := by
  have other : ¬ (2 : ℤ)^depth ∣ b := fun h => visible (eq.dvd_iff.mpr h)
  have az : a ≠ 0 := by rintro rfl; exact visible (dvd_zero _)
  have bz : b ≠ 0 := by rintro rfl; exact other (dvd_zero _)
  have orderA : padicValInt 2 a < depth := by
    by_contra! h
    exact visible ((padicValInt_dvd_iff (p := 2) depth a).mpr (Or.inr h))
  have orderB : padicValInt 2 b < depth := by
    by_contra! h
    exact other ((padicValInt_dvd_iff (p := 2) depth b).mpr (Or.inr h))
  have preserve (k : ℕ) (le : k ≤ depth) : (2 : ℤ)^k ∣ a ↔ (2 : ℤ)^k ∣ b :=
    (Int.ModEq.of_dvd (pow_dvd_pow (2 : ℤ) le) eq).dvd_iff
  apply Nat.le_antisymm
  · have d := (preserve _ orderA.le).mp (padicValInt_dvd (p := 2) a)
    exact ((padicValInt_dvd_iff (p := 2) _ b).mp d).resolve_left bz
  · have d := (preserve _ orderB.le).mpr (padicValInt_dvd (p := 2) b)
    exact ((padicValInt_dvd_iff (p := 2) _ a).mp d).resolve_left az

end Erdos132.DyadicCongruence

#print axioms Erdos132.DyadicCongruence.same_grade
