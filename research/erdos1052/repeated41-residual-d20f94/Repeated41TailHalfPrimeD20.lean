import Repeated41TailTwoGapsD20
import Repeated41TailResidualSquaresD20

/-! Refine the composite half-exponent bound using the two forbidden squares. -/

namespace Repeated41TailHalfPrimeD20
open Repeated41Tail1913Structure Repeated41TailTwoGapsD20 Repeated41TailResidualSquaresD20

/-- Below twice 2657 ⋅ 3001, the only remaining composite half-exponent is
2657 ⋅ 2659. Both equal-factor products have been ruled out independently. -/
theorem prime_or_mixed_or_large {a : Nat} {ordinary : Nat → Prop} (L : Laws (a / 2) ordinary)
    (ha : a % 4 = 2) (h20 : a % 20 ≠ 10) (h28 : a % 28 ≠ 14)
    (h64 : 64 ≤ a) (h3 : ¬3 ∣ a) :
    Repeated41TailRows.PrimeDivisors (a / 2) ∨ a = 14129926 ∨ 15947314 ≤ a := by
  by_cases high : 15947314 ≤ a
  · exact Or.inr (Or.inr high)
  by_cases mixed : a = 14129926
  · exact Or.inr (Or.inl mixed)
  left
  refine ⟨by omega, ?_⟩
  intro d hd
  by_cases one : d = 1
  · exact Or.inl one
  obtain ⟨q, hq⟩ := hd
  by_cases unit : q = 1
  · exact Or.inr (by simpa [unit] using hq.symm)
  have nonzero (x y : Nat) (eq : a / 2 = x * y) : x ≠ 0 := by
    intro h
    simp [h] at eq
    omega
  have hq' : a / 2 = q * d := by simpa [Nat.mul_comm] using hq
  have dpos := nonzero d q hq
  have qpos := nonzero q d hq'
  have dc := divisor_cases L ha h20 h28 h64 h3 (d := d) ⟨q, hq⟩ (by omega)
  have qc := divisor_cases L ha h20 h28 h64 h3 (d := q) ⟨d, hq'⟩ (by omega)
  have dl : 2657 ≤ d := by omega
  have ql : 2657 ≤ q := by omega
  have noLarge (x y : Nat) (hx : 2657 ≤ x) (eq : a / 2 = x * y) : ¬3001 ≤ y := by
    intro h
    have hp := Nat.mul_le_mul hx h
    change 7973657 ≤ x * y at hp
    omega
  have dsmall := noLarge q d ql hq'
  have qsmall := noLarge d q dl hq
  have ed : d = 2657 ∨ d = 2659 := by omega
  have eq : q = 2657 ∨ q = 2659 := by omega
  rcases ed with rfl | rfl <;> rcases eq with rfl | rfl
  · have bad : 2657^2 ∣ a / 2 := hq ▸ Nat.dvd_refl _
    exact (exclude2657_squared L bad).elim
  · omega
  · omega
  · have bad : 2659^2 ∣ a / 2 := hq ▸ Nat.dvd_refl _
    exact (exclude2659_squared L bad).elim

end Repeated41TailHalfPrimeD20
#print axioms Repeated41TailHalfPrimeD20.prime_or_mixed_or_large
