import W9061584.OrderedTail
import Mathlib.Data.ZMod.Basic

/-!
# A complementary-divisor congruence for all prime-power tails

For an integer coprime to six, every divisor is its own inverse modulo 24.
Consequently paired complementary divisors have the same sum after
multiplication by the integer. The proof below uses the prime-power
recurrence, so it applies directly to the existing TailFactors interface.
-/

namespace W9061584.Search

private theorem square_of_unit24 : ∀ a b : ZMod 24, a * b = 1 → a ^ 2 = 1 := by
  decide +kernel

private theorem prime_square24 {p : ℕ} (hp : p.Prime) (large : 5 ≤ p) :
    (p : ZMod 24) ^ 2 = 1 := by
  have h2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have h3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  have h24 : ¬ p ∣ 24 := by
    rw [show (24 : ℕ) = 2*(2*(2*3)) by decide]
    simp only [hp.dvd_mul, h2, h3, or_self, not_false_eq_true]
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime p 24).mpr (hp.coprime_iff_not_dvd.mpr h24)
  have hh := square_of_unit24 (u : ZMod 24) (↑(u⁻¹) : ZMod 24) (by simp)
  simpa only [hu] using hh

private theorem geomSum_fixed24 (p : ℕ) (hp : (p : ZMod 24) ^ 2 = 1) (e : ℕ) :
    (p : ZMod 24)^e * (geomSum p e : ZMod 24) = (geomSum p e : ZMod 24) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have next := congrArg (fun x : ℕ => (x : ZMod 24)) (geomSum_succ p e)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at next
    have addlast : geomSum p (e+1) = geomSum p e + p^(e+1) := by
      simp only [geomSum, geomTail]
      omega
    have last := congrArg (fun x : ℕ => (x : ZMod 24)) addlast
    simp only [Nat.cast_add, Nat.cast_pow] at last
    calc
      _ = ((p : ZMod 24)^e * (geomSum p e : ZMod 24)) * (p : ZMod 24)^2 +
            (p : ZMod 24)^(e+1) := by rw [next, pow_succ]; ring
      _ = _ := by rw [ih, hp, mul_one, ← last]

theorem TailFactors.fixed24 {lo m r z : ℕ} (h : TailFactors lo m r z) :
    5 ≤ lo → (r : ZMod 24) * (z : ZMod 24) = (z : ZMod 24) := by
  induction h with
  | nil => intro _; simp
  | @cons lo p e m r z hp _ hl _ _ ih =>
    intro large
    have first := geomSum_fixed24 p (prime_square24 hp (large.trans hl)) e
    have rest := ih (by omega)
    push_cast
    calc
      _ = ((p : ZMod 24)^e * (geomSum p e : ZMod 24)) * ((r : ZMod 24) * z) := by ring
      _ = _ := by rw [first, rest]

theorem TailFactors.mod24 {lo m r z : ℕ} (h : TailFactors lo m r z) (large : 5 ≤ lo) :
    (r * z) % 24 = z % 24 := by
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
  simpa only [Nat.cast_mul] using h.fixed24 large

end W9061584.Search
