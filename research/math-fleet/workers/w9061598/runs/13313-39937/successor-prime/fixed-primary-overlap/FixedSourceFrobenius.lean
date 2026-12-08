import Mathlib

namespace E1052.FixedSourceFrobenius

/-- If a prime-power map interchanges two factors, their powers agree at every
multiple of the successor.  This argument only uses commutative multiplication. -/
theorem swapped_powers {R : Type*} [CommMonoid R] {a b : R} {p E : ℕ}
    (ha : a ^ p = b) (hb : b ^ p = a) (hE : p + 1 ∣ E) :
    a ^ E = b ^ E := by
  obtain ⟨k, hk⟩ := hE
  have hbase : a ^ (p+1) = b ^ (p+1) := by
    calc
      a ^ (p+1) = b * a := by rw [pow_succ, ha]
      _ = a * b := mul_comm _ _
      _ = b ^ (p+1) := by rw [pow_succ, hb]
  simp only [hk, pow_mul, hbase]

/-- A root of a monic quadratic sends any linear polynomial vanishing there
to an explicit zero in the base ring after multiplication by its conjugate. -/
theorem linear_norm_vanishes {R : Type*} [CommRing R] {y u v L K : R}
    (hy : y ^ 2 = L * y - K) (hf : u + v * y = 0) :
    u ^ 2 + L * u * v + K * v ^ 2 = 0 := by
  calc
    u ^ 2 + L*u*v + K*v^2 = u^2 + L*u*v + (L*y-y^2)*v^2 := by rw [hy]; ring
    _ = (u+v*y)*(u+v*(L-y)) := by ring
    _ = 0 := by rw [hf, zero_mul]

/-- An invertible quartic-period norm excludes a Frobenius interchange at a
smooth successor.  The coefficient identity is the checked modular power's odd part. -/
theorem quartic_period_obstruction {F : Type*} [Field F]
    {x c u v L K : F} {p E : ℕ} (h2 : (2 : F) ≠ 0) (hx : x ≠ 0)
    (hpoly : x ^ 4 = L * x ^ 2 - K)
    (hplus : (c+x)^p = c-x) (hminus : (c-x)^p = c+x)
    (hE : p+1 ∣ E) (hodd : (c+x)^E - (c-x)^E = 2*x*(u+v*x^2))
    (hnorm : u^2 + L*u*v + K*v^2 ≠ 0) : False := by
  have hequal := swapped_powers hplus hminus hE
  have hprod : (2:F)*x*(u+v*x^2) = 0 := by rw [← hodd, hequal, sub_self]
  have hroot : u+v*x^2 = 0 := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero h2 hx)
  have hy : (x^2)^2 = L*x^2-K := by
    calc
      (x^2)^2 = x^4 := by ring
      _ = L*x^2-K := hpoly
  exact hnorm (linear_norm_vanishes hy hroot)

end E1052.FixedSourceFrobenius
