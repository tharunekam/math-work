import FiniteFieldPolarity
import Mathlib.FieldTheory.Finite.GaloisField

namespace Ramsey552.FiniteFieldPolarity
open SimpleGraph

/-- Parsons's exact value at every prime power q = p^n with positive exponent. -/
theorem prime_power_square {p n : Nat} (prime : p.Prime) (positive : n ≠ 0) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin (p^n * p^n))) =
      p^n * p^n + p^n + 1 := by
  classical
  letI : Fact p.Prime := ⟨prime⟩
  letI : Fintype (GaloisField p n) := Fintype.ofFinite (GaloisField p n)
  apply square (GaloisField p n)
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card p n positive

end Ramsey552.FiniteFieldPolarity
