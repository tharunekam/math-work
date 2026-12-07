prelude
import Init.Omega
import Init.Data.Nat.Dvd

namespace CubeGridResearch.MixedDenominators

private theorem cube_step (x d : Nat) :
    (x + d) ^ 3 = x ^ 3 + d * (x + d) ^ 2 + d * x * (x + d) + d * x ^ 2 := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul]
  simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.mul_left_comm, Nat.mul_comm]

private theorem cube_gap (x z : Nat) (hxz : x ≤ z) :
    (z - x) * z ^ 2 ≤ z ^ 3 - x ^ 3 := by
  have hs : x + (z - x) = z := by omega
  have he := cube_step x (z - x)
  rw [hs] at he
  omega

/-- If the factors of the denominator force the indicated divisibilities,
the factor dividing the sum of the numerators is bounded by the outer cube gap. -/
theorem sum_factor_bound {x y z A B D : Nat}
    (hxy : x < y) (hyz : y < z) (hA : 0 < A) (hB : 0 < B)
    (hgap : A ^ 3 ∣ 3 * (y - x)) (hsum : B ^ 3 ∣ x + y + z)
    (hcubes : z ^ 3 - x ^ 3 = D * (A * B) ^ 3) :
    B ^ 3 ≤ 27 * D := by
  have ha : A ^ 3 ≤ 3 * (y - x) := Nat.le_of_dvd (by omega) hgap
  have hb' : B ^ 3 ≤ x + y + z := Nat.le_of_dvd (by omega) hsum
  have hb : B ^ 3 ≤ 3 * z := by omega
  have hg : (y - x) * z ^ 2 ≤ z ^ 3 - x ^ 3 :=
    Nat.le_trans (Nat.mul_le_mul_right (z ^ 2) (show y - x ≤ z - x by omega))
      (cube_gap x z (by omega))
  have hproduct : B ^ 3 * (A * B) ^ 3 ≤ (27 * D) * (A * B) ^ 3 := calc
    B ^ 3 * (A * B) ^ 3 = A ^ 3 * (B ^ 3 * B ^ 3) := by
      simp only [Nat.mul_pow]
      simp only [Nat.mul_left_comm]
    _ ≤ (3 * (y - x)) * ((3 * z) * (3 * z)) :=
      Nat.mul_le_mul ha (Nat.mul_le_mul hb hb)
    _ = 27 * ((y - x) * z ^ 2) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      change (3 * (y - x)) * ((3 * z) * (3 * z)) =
        (3 * (3 * 3)) * ((y - x) * (z * z))
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ 27 * (z ^ 3 - x ^ 3) := Nat.mul_le_mul_left 27 hg
    _ = (27 * D) * (A * B) ^ 3 := by rw [hcubes, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hproduct (Nat.pow_pos (Nat.mul_pos hA hB))

/-- The complementary factor is bounded using the size of the inner cube gap. -/
theorem gap_factor_bound {x y A B D : Nat}
    (hxy : x < y) (hA : 0 < A) (hgap : A ^ 3 ∣ 3 * (y - x))
    (hcubes : y ^ 3 - x ^ 3 = D * (A * B) ^ 3) :
    A ^ 6 ≤ 27 * D * B ^ 3 := by
  have ha : A ^ 3 ≤ 3 * (y - x) := Nat.le_of_dvd (by omega) hgap
  have hdiff : y - x ≤ y := by omega
  have hg : (y - x) ^ 3 ≤ y ^ 3 - x ^ 3 := calc
    (y - x) ^ 3 = (y - x) * ((y - x) * (y - x)) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] <;> simp only [Nat.mul_comm]
    _ ≤ (y - x) * (y * y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hdiff hdiff)
    _ = (y - x) * y ^ 2 := by simp [Nat.pow_succ]
    _ ≤ y ^ 3 - x ^ 3 := cube_gap x y (by omega)
  have hproduct : A ^ 6 * A ^ 3 ≤ (27 * D * B ^ 3) * A ^ 3 := calc
    A ^ 6 * A ^ 3 = A ^ 3 * (A ^ 3 * A ^ 3) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ (3 * (y - x)) * ((3 * (y - x)) * (3 * (y - x))) :=
      Nat.mul_le_mul ha (Nat.mul_le_mul ha ha)
    _ = 27 * (y - x) ^ 3 := by
      change (3 * (y - x)) * ((3 * (y - x)) * (3 * (y - x))) =
        (3 * (3 * 3)) * ((1 * (y - x) * (y - x)) * (y - x))
      simp only [Nat.one_mul]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ 27 * (y ^ 3 - x ^ 3) := Nat.mul_le_mul_left _ hg
    _ = (27 * D * B ^ 3) * A ^ 3 := by
      rw [hcubes, Nat.mul_pow]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_right hproduct (Nat.pow_pos hA)

#print axioms sum_factor_bound
#print axioms gap_factor_bound

end CubeGridResearch.MixedDenominators
