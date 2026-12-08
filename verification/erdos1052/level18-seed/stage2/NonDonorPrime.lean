import NonDonorCore
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

namespace NonDonorPrime

/-- A distinguished prime of the pure level-18 seed sees 53 as a nonsquare. -/
theorem base_nonsquare {p : ℕ} (prime : p.Prime) (seed : p ∣ 53^(2^18) + 1)
    (res : p % 1048576 = 524289) : ¬ IsSquare (53 : ZMod p) := by
  have hpFact : Fact p.Prime := ⟨prime⟩
  have lb := Nat.mod_le p 1048576
  rw [res] at lb
  have bound := Nat.lt_of_lt_of_le (by decide : 53 < 524289) lb
  have base_ne : (53 : ZMod p) ≠ 0 := by
    intro eqn
    have hd := (ZMod.natCast_eq_zero_iff 53 p).mp eqn
    exact (Nat.not_le_of_lt bound) (Nat.le_of_dvd (by decide) hd)
  rintro ⟨x, hx⟩
  have xs : x^2 = (53 : ZMod p) := by simpa only [pow_two] using hx.symm
  have xn : x ≠ 0 := by
    intro zero
    apply base_ne
    simpa only [zero, zero_mul] using hx
  have square : x.val^2 % p = 53 % p := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
    rw [Nat.cast_pow, ZMod.natCast_zmod_val]
    exact xs
  have fermat : x.val^(p-1) % p = 1 := by
    have f : x.val^(p-1) % p = 1 % p := by
      apply (ZMod.natCast_eq_natCast_iff' _ _ p).mp
      rw [Nat.cast_pow, ZMod.natCast_zmod_val, Nat.cast_one]
      exact ZMod.pow_card_sub_one_eq_one xn
    simpa only [Nat.mod_eq_of_lt (Nat.lt_trans (by decide : 1 < 53) bound)] using f
  set_option exponentiation.threshold 262144 in
    exact NonDonorCore.no_fermat_square (p := p) (a := x.val) seed res square fermat

/-- Reciprocity at the prime 53 shows that p is a quadratic nonresidue mod 53. -/
theorem prime_nonsquare_mod53 {p : ℕ} (prime : p.Prime) (seed : p ∣ 53^(2^18) + 1)
    (res : p % 1048576 = 524289) : ¬ IsSquare (p : ZMod 53) := by
  have hpFact : Fact p.Prime := ⟨prime⟩
  have h53Fact : Fact (Nat.Prime 53) := ⟨by decide⟩
  have lb := Nat.mod_le p 1048576
  rw [res] at lb
  have p2 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 2 < 524289) lb)
  exact fun sq => base_nonsquare prime seed res
    ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
      (p := 53) (q := p) (by decide) p2).mp sq)

/-- The successor p+1 makes zero contribution to the 53-adic donor budget. -/
theorem successor_not_dvd {p : ℕ} (prime : p.Prime) (seed : p ∣ 53^(2^18) + 1)
    (res : p % 1048576 = 524289) : ¬ 53 ∣ p+1 := by
  intro divisor
  apply prime_nonsquare_mod53 prime seed res
  refine ⟨23, ?_⟩
  clear prime seed res
  calc
    (p : ZMod 53) = (52 : ZMod 53) :=
      (ZMod.natCast_eq_natCast_iff' p 52 53).mpr (by omega)
    _ = (23 : ZMod 53) * 23 := by decide

theorem valuation_zero {p : ℕ} (prime : p.Prime) (seed : p ∣ 53^(2^18) + 1)
    (res : p % 1048576 = 524289) : (p+1).factorization 53 = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (successor_not_dvd prime seed res)

end NonDonorPrime
