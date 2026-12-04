import Mathlib

open scoped BigOperators

namespace W34WeightedInterval

variable {ι : Type*}

/-- A nonnegative weighted moment lies between the endpoint times the mass. -/
theorem weightedMoment_bounds
    (s : Finset ι) (x w : ι → ℝ) (L U mass : ℝ)
    (hx : ∀ i ∈ s, L ≤ x i ∧ x i ≤ U)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hmass : ∑ i ∈ s, w i = mass) :
    L * mass ≤ (∑ i ∈ s, x i * w i) ∧
      (∑ i ∈ s, x i * w i) ≤ U * mass := by
  constructor
  · calc
      L * mass = ∑ i ∈ s, L * w i := by rw [← hmass, Finset.mul_sum]
      _ ≤ ∑ i ∈ s, x i * w i :=
        Finset.sum_le_sum (fun i hi =>
          mul_le_mul_of_nonneg_right (hx i hi).1 (hw i hi))
  · calc
      (∑ i ∈ s, x i * w i) ≤ ∑ i ∈ s, U * w i :=
        Finset.sum_le_sum (fun i hi =>
          mul_le_mul_of_nonneg_right (hx i hi).2 (hw i hi))
      _ = U * mass := by rw [← hmass, Finset.mul_sum]

/-- Weights in [0,1] have mass between zero and the number of positions. -/
theorem mass_bounds
    (s : Finset ι) (p : ι → ℝ) (r : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (hmass : ∑ i ∈ s, p i = r) :
    0 ≤ r ∧ r ≤ (s.card : ℝ) := by
  constructor
  · rw [← hmass]
    exact Finset.sum_nonneg (fun i hi => (hp i hi).1)
  · calc
      r = ∑ i ∈ s, p i := hmass.symm
      _ ≤ ∑ _i ∈ s, (1 : ℝ) :=
        Finset.sum_le_sum (fun i hi => (hp i hi).2)
      _ = (s.card : ℝ) := by simp

/-- Equal-mass weights bounded above by one have moment difference at most
the interval length times their common missing mass. Lower bounds on the
original weights are unnecessary for this complement argument. -/
theorem abs_weightedMoment_sub_le
    (s : Finset ι) (x p q : ι → ℝ) (L U r : ℝ)
    (hx : ∀ i ∈ s, L ≤ x i ∧ x i ≤ U)
    (hp : ∀ i ∈ s, p i ≤ 1)
    (hq : ∀ i ∈ s, q i ≤ 1)
    (hpMass : ∑ i ∈ s, p i = r)
    (hqMass : ∑ i ∈ s, q i = r) :
    |(∑ i ∈ s, x i * p i) - (∑ i ∈ s, x i * q i)| ≤
      (U - L) * ((s.card : ℝ) - r) := by
  have hpComp :
      (∑ i ∈ s, (1 - p i)) = (s.card : ℝ) - r := by
    simp [Finset.sum_sub_distrib, hpMass]
  have hqComp :
      (∑ i ∈ s, (1 - q i)) = (s.card : ℝ) - r := by
    simp [Finset.sum_sub_distrib, hqMass]
  obtain ⟨hpLo, hpHi⟩ :=
    weightedMoment_bounds s x (fun i => 1 - p i) L U
      ((s.card : ℝ) - r) hx
      (fun i hi => sub_nonneg.mpr (hp i hi)) hpComp
  obtain ⟨hqLo, hqHi⟩ :=
    weightedMoment_bounds s x (fun i => 1 - q i) L U
      ((s.card : ℝ) - r) hx
      (fun i hi => sub_nonneg.mpr (hq i hi)) hqComp
  have hcomp :
      (∑ i ∈ s, x i * p i) - (∑ i ∈ s, x i * q i) =
        (∑ i ∈ s, x i * (1 - q i)) -
          (∑ i ∈ s, x i * (1 - p i)) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    ring
  rw [hcomp]
  apply abs_le.mpr
  constructor
  · nlinarith [hqLo, hpHi]
  · nlinarith [hqHi, hpLo]

/-- A signed moment displacement t*r/2 forces a missing-mass bound.
No positivity of r or nonemptiness of s is required. -/
theorem signedMoment_interval_bound
    (s : Finset ι) (x p q : ι → ℝ) (L U r t : ℝ)
    (hx : ∀ i ∈ s, L ≤ x i ∧ x i ≤ U)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1)
    (hpMass : ∑ i ∈ s, p i = r)
    (hqMass : ∑ i ∈ s, q i = r)
    (hmoment :
      (∑ i ∈ s, x i * p i) - (∑ i ∈ s, x i * q i) = t * r / 2) :
    |t| * r / 2 ≤ (U - L) * ((s.card : ℝ) - r) := by
  have hr : 0 ≤ r := (mass_bounds s p r hp hpMass).1
  have hbound :=
    abs_weightedMoment_sub_le s x p q L U r hx
      (fun i hi => (hp i hi).2) (fun i hi => (hq i hi).2) hpMass hqMass
  rw [hmoment] at hbound
  simpa [abs_div, abs_mul, abs_of_nonneg hr] using hbound

/-- The same bound rearranged without division by the mass or interval span. -/
theorem signedMoment_mass_bound
    (s : Finset ι) (x p q : ι → ℝ) (L U r t : ℝ)
    (hx : ∀ i ∈ s, L ≤ x i ∧ x i ≤ U)
    (hp : ∀ i ∈ s, 0 ≤ p i ∧ p i ≤ 1)
    (hq : ∀ i ∈ s, 0 ≤ q i ∧ q i ≤ 1)
    (hpMass : ∑ i ∈ s, p i = r)
    (hqMass : ∑ i ∈ s, q i = r)
    (hmoment :
      (∑ i ∈ s, x i * p i) - (∑ i ∈ s, x i * q i) = t * r / 2) :
    (U - L + |t| / 2) * r ≤ (U - L) * (s.card : ℝ) := by
  have hbound :=
    signedMoment_interval_bound s x p q L U r t hx hp hq hpMass hqMass hmoment
  nlinarith [hbound]

end W34WeightedInterval
