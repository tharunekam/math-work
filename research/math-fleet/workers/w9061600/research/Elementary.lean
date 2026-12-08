import Mathlib

/-! Elementary consequences of the registered Mordell equation and identities for the
quadratic descent. All variables in the original equation are natural numbers. -/

namespace Mordell82

private theorem eight_table :
    ∀ a b : ZMod 8, a ^ 2 = b ^ 3 + 82 →
      (a = 1 ∨ a = 3 ∨ a = 5 ∨ a = 7) ∧ b = 7 := by
  decide

theorem residues (x y : ℕ) (h : x ^ 2 = y ^ 3 + 82) :
    ((x : ZMod 8) = 1 ∨ (x : ZMod 8) = 3 ∨ (x : ZMod 8) = 5 ∨ (x : ZMod 8) = 7) ∧
    (y : ZMod 8) = 7 := by
  apply eight_table
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using
    congrArg (fun n : ℕ => (n : ZMod 8)) h

theorem common_divisor_eq_one (x y d : ℕ) (h : x ^ 2 = y ^ 3 + 82)
    (hx : d ∣ x) (hy : d ∣ y) : d = 1 := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  have hx2 : d ^ 2 ∣ x ^ 2 := ⟨u ^ 2, by rw [hu]; ring⟩
  have hy3 : d ^ 2 ∣ y ^ 3 := ⟨d * v ^ 3, by rw [hv]; ring⟩
  have hdiff := Nat.dvd_sub hx2 hy3
  have he : x ^ 2 - y ^ 3 = 82 := by omega
  rw [he] at hdiff
  have hle : d ^ 2 ≤ 82 := Nat.le_of_dvd (by decide) hdiff
  have hd : d ≤ 9 := by
    by_contra! hten
    have ht : 10 ≤ d := by omega
    nlinarith [Nat.mul_le_mul ht ht]
  interval_cases d <;> first | rfl | norm_num at hdiff

theorem coprime_coordinates (x y : ℕ) (h : x ^ 2 = y ^ 3 + 82) : x.Coprime y :=
  common_divisor_eq_one x y (x.gcd y) h (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)

theorem unweighted_cube (a b : ℤ) : 3 * a ^ 2 * b + 82 * b ^ 3 ≠ 1 := by
  intro h
  rcases le_or_gt b 0 with hb | hb
  · nlinarith only [h, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hb,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hb]
  · have hb1 : 0 ≤ b - 1 := by omega
    have hb2 : 0 ≤ b + 1 := by omega
    nlinarith only [h, hb1, mul_nonneg (sq_nonneg a) hb.le,
      mul_nonneg hb1 (mul_nonneg hb.le hb2)]

def thue (u v : ℤ) : ℤ := u ^ 3 + 3 * u * v ^ 2 - 18 * v ^ 3

theorem positive_unit_coefficient (a b : ℤ) :
    a ^ 3 + 27 * a ^ 2 * b + 246 * a * b ^ 2 + 738 * b ^ 3 =
      thue (a + 9 * b) b := by unfold thue; ring

theorem negative_unit_coefficient (a b : ℤ) :
    a ^ 3 - 27 * a ^ 2 * b + 246 * a * b ^ 2 - 738 * b ^ 3 =
      thue (a - 9 * b) (-b) := by unfold thue; ring

theorem negative_integral_point : (9 : ℤ) ^ 2 = (-1 : ℤ) ^ 3 + 82 := by decide

end Mordell82
