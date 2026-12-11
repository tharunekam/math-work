import Mathlib

namespace FleetHelpers.OccupancyOrbitMarginal

/-- Combined union and Harris incremental repair estimate. -/
def repair (u h m : ℝ) : ℝ := min u (m * (1 - h))

/-- Inserting an orbit contribution multiplies the residual survival factor. -/
def marginal (u h m du dh : ℝ) : ℝ :=
  repair (u + du) (h * dh) m - repair u h m

theorem harris_marginal (h m dh : ℝ) :
    m * (1 - h * dh) - m * (1 - h) = m * h * (1 - dh) := by
  ring

theorem repair_nonneg (u h m : ℝ) (hu : 0 ≤ u) (hh : h ≤ 1) (hm : 0 ≤ m) :
    0 ≤ repair u h m := by
  unfold repair
  exact le_min hu (mul_nonneg hm (sub_nonneg.mpr hh))

/-- Exact two-orbit objective difference when moving a single parent. -/
theorem move_delta (u h m du dh v j w dv dj : ℝ) :
    repair u h m + repair (v + dv) (j * dj) w -
      (repair (u + du) (h * dh) m + repair v j w) =
      marginal v j w dv dj - marginal u h m du dh := by
  unfold marginal
  ring

/-- Pointwise minimum preserves the Jensen lower bound for concavity. -/
theorem min_mix_le (a b c d t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * min a b + (1 - t) * min c d ≤
      min (t * a + (1 - t) * c) (t * b + (1 - t) * d) := by
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  apply le_min
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left a b) ht)
      (mul_le_mul_of_nonneg_left (min_le_left c d) hs)
  · exact add_le_add (mul_le_mul_of_nonneg_left (min_le_right a b) ht)
      (mul_le_mul_of_nonneg_left (min_le_right c d) hs)

/-- A Jensen bound guarantees at least one endpoint no worse than the mixture. -/
theorem endpoint_choice (a b z t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : t * a + (1 - t) * b ≤ z) : a ≤ z ∨ b ≤ z := by
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht'
  have h : t * min a b + (1 - t) * min a b ≤
      t * a + (1 - t) * b :=
    add_le_add (mul_le_mul_of_nonneg_left (min_le_left a b) ht)
      (mul_le_mul_of_nonneg_left (min_le_right a b) hs)
  have he : t * min a b + (1 - t) * min a b = min a b := by ring
  rw [he] at h
  by_cases hab : a ≤ b
  · left
    rw [min_eq_left hab] at h
    exact h.trans hz
  · right
    rw [min_eq_right (le_of_not_ge hab)] at h
    exact h.trans hz

/-- The terms of a one-coordinate derivative with nonnegative coefficients
are nondecreasing on the nonnegative half-line. -/
theorem derivative_mono {ι : Type*} (s : Finset ι) (a : ι → ℝ) (n : ι → ℕ)
    (m x y : ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (hx : 0 ≤ x) (hxy : x ≤ y) :
    -m + s.sum (fun i => a i * x ^ n i) ≤
      -m + s.sum (fun i => a i * y ^ n i) := by
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy (n i)) (ha i hi)

end FleetHelpers.OccupancyOrbitMarginal
