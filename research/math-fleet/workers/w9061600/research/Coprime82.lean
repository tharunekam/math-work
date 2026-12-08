import Mathlib

/-! Coprimality of the conjugate factors of a hypothetical natural solution of
the Mordell equation with constant 82. The argument works in every
commutative ring carrying a square root of 82. -/
namespace Mordell82

theorem coprime_discriminant {x y : ℕ} (eqn : x ^ 2 = y ^ 3 + 82) :
    Nat.Coprime 328 (y ^ 3) := by
  have h2 : ¬ 2 ∣ y := by
    rintro ⟨k, rfl⟩
    have cube : 4 ∣ (2 * k) ^ 3 := ⟨2 * k ^ 3, by ring⟩
    have rem := congrArg (fun n : ℕ => n % 4) eqn
    change x ^ 2 % 4 = ((2 * k) ^ 3 + 82) % 4 at rem
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd cube] at rem
    have table : ∀ a : Fin 4, a.val ^ 2 % 4 ≠ 2 := by decide
    have impossible := table ⟨x % 4, Nat.mod_lt _ (by decide)⟩
    rw [Nat.pow_mod] at rem
    exact impossible (by simpa using rem)
  have h41 : ¬ 41 ∣ y := by
    rintro ⟨k, rfl⟩
    have cube : 41 ∣ (41 * k) ^ 3 := ⟨41 ^ 2 * k ^ 3, by ring⟩
    have sq : 41 ∣ x ^ 2 := eqn.symm ▸ dvd_add cube (by decide : 41 ∣ 82)
    obtain ⟨z, rfl⟩ := (by decide : Nat.Prime 41).dvd_of_dvd_pow sq
    ring_nf at eqn
    omega
  have p2 := Nat.prime_two.coprime_iff_not_dvd.mpr h2
  have p41 := (by decide : Nat.Prime 41).coprime_iff_not_dvd.mpr h41
  have combined : Nat.Coprime (2 ^ 3 * 41) y :=
    Nat.coprime_mul_iff_left.mpr ⟨p2.pow_left 3, p41⟩
  exact combined.pow_right 3

theorem conjugate_factors_coprime {R : Type*} [CommRing R] {x y : ℕ}
    (eqn : x ^ 2 = y ^ 3 + 82) {t : R} (ht : t ^ 2 = 82) :
    IsCoprime ((x : R) + t) ((x : R) - t) := by
  have cop := coprime_discriminant eqn
  have bez := Nat.gcd_eq_gcd_ab 328 (y ^ 3)
  rw [cop.gcd_eq_one] at bez
  push_cast at bez
  have hz : IsCoprime (328 : ℤ) ((y : ℤ) ^ 3) := by
    refine ⟨Nat.gcdA 328 (y ^ 3), Nat.gcdB 328 (y ^ 3), ?_⟩
    linear_combination -bez
  have hr := hz.intCast (R := R)
  push_cast at hr
  obtain ⟨u, v, huv⟩ := hr
  have hx := congrArg (fun n : ℕ => (n : R)) eqn
  push_cast at hx
  refine ⟨u * (((x : R) + t) - (x - t)) + v * (x - t),
    -u * (((x : R) + t) - (x - t)), ?_⟩
  calc
    _ = u * (4 * t ^ 2) + v * ((x : R) ^ 2 - t ^ 2) := by ring
    _ = 1 := by rw [ht, hx]; linear_combination huv

end Mordell82

#print axioms Mordell82.coprime_discriminant
#print axioms Mordell82.conjugate_factors_coprime
