import W96TripleFingerprint

/-! Four marks with differences in the ratio two yield one linear equation
for the rotation of an affine exponential graph. -/

namespace W96TripleFingerprint

/-- Difference of the two shifted triple products after one difference doubles. -/
theorem doubled_gap_factor {K : Type*} [CommRing K] (z d y t : K) :
    (z + d + t)^2 * (y + t) - (z + t)^2 * (y + 2*d + t) =
      d * ((d + 2 * (y - z)) * t + ((2*z + d)*y - 2*z^2)) := by
  ring

/-- The fixed nonzero difference can be cancelled over any field. -/
theorem doubled_gap_linear {K : Type*} [Field K] {z d y t : K} (hd : d ≠ 0)
    (h : (z + d + t)^2 * (y + t) = (z + t)^2 * (y + 2*d + t)) :
    (d + 2 * (y - z)) * t + ((2*z + d)*y - 2*z^2) = 0 := by
  have hz : d * ((d + 2 * (y - z)) * t + ((2*z + d)*y - 2*z^2)) = 0 := by
    rw [← doubled_gap_factor, h, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left hd

/-- The four concrete graph equations force the same linear root as the
certificate, including when the surrounding field is infinite. -/
theorem doubled_gap_of_affine {K : Type*} [Field K] (z d y : ℕ) (G A t : K)
    (hA : A ≠ 0) (hd : (d : K) ≠ 0)
    (hz : G^z = A*((z : K)+t)) (hx : G^(z+d) = A*((z : K)+(d : K)+t))
    (hy : G^y = A*((y : K)+t))
    (hw : G^(y+2*d) = A*((y : K)+2*(d : K)+t)) :
    ((d : K) + 2*((y : K)-(z : K)))*t +
      ((2*(z : K)+(d : K))*(y : K)-2*(z : K)^2) = 0 := by
  apply doubled_gap_linear hd
  apply mul_right_cancel₀ (pow_ne_zero 3 hA)
  calc
    ((z : K) + (d : K) + t)^2 * ((y : K) + t) * A^3 =
        (A*((z : K)+(d : K)+t))^2 * (A*((y : K)+t)) := by ring
    _ = (G^(z+d))^2 * G^y := by rw [hx, hy]
    _ = G^((z+d)*2 + y) := by simp only [pow_add, pow_mul]
    _ = G^(z*2 + (y+2*d)) := by
      exact congrArg (fun n : ℕ => G^n) (by omega)
    _ = (G^z)^2 * G^(y+2*d) := by simp only [pow_add, pow_mul]
    _ = ((z : K) + t)^2 * ((y : K) + 2*(d : K) + t) * A^3 := by
      rw [hz, hw]
      ring

end W96TripleFingerprint
