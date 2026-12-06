import Mathlib

/-! Finite weighted matrix identities for the marked vacancy restriction. -/

namespace MathFleet.W58.MarkedVacancyTilt

open scoped BigOperators

variable {I : Type*} [Fintype I]

def mean (w f : I → ℝ) : ℝ := ∑ i, w i * f i

def pair (w : I → ℝ) (V : I → I → ℝ) : ℝ :=
  mean w (fun i => mean w (V i))

private theorem mean_mono (w f g : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, f i ≤ g i) : mean w f ≤ mean w g :=
  Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))

private theorem mean_const (w : I → ℝ) (hw : ∑ i, w i = 1) (a : ℝ) :
    mean w (fun _ => a) = a := by
  unfold mean
  rw [← Finset.sum_mul, hw, one_mul]

private theorem mean_scale (w : I → ℝ) (a : ℝ) (f : I → ℝ) :
    mean w (fun i => a * f i) = a * mean w f := by
  unfold mean
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem mean_add (w f g : I → ℝ) :
    mean w (fun i => f i + g i) = mean w f + mean w g := by
  simp only [mean, mul_add, Finset.sum_add_distrib]

private theorem pair_mono (w : I → ℝ) (A B : I → I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h : ∀ i j, A i j ≤ B i j) :
    pair w A ≤ pair w B :=
  mean_mono w _ _ hw (fun i => mean_mono w _ _ hw (h i))

private theorem pair_scale (w : I → ℝ) (a : ℝ) (A : I → I → ℝ) :
    pair w (fun i j => a * A i j) = a * pair w A := by
  simp only [pair, mean_scale]

private theorem pair_add (w : I → ℝ) (A B : I → I → ℝ) :
    pair w (fun i j => A i j + B i j) = pair w A + pair w B := by
  simp only [pair, mean_add]

private theorem pair_separate (w f g : I → ℝ) :
    pair w (fun i j => f i * g j) = mean w f * mean w g := by
  unfold pair
  simp only [mean_scale]
  unfold mean
  simp only [← mul_assoc, Finset.sum_mul]

private theorem pair_transpose (w : I → ℝ) (A : I → I → ℝ) :
    pair w (fun i j => A j i) = pair w A := by
  unfold pair mean
  simp only [Finset.mul_sum]
  calc
    _ = ∑ i, ∑ j, w j * (w i * A j i) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := Finset.sum_comm

/-- A bounded kernel has controlled quadratic remainder on every centered mark. -/
theorem centered_remainder (w z : I → ℝ) (V : I → I → ℝ) (L : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hz : mean w z = 0)
    (hL : 0 ≤ L) (hV : ∀ i j, 0 ≤ V i j ∧ V i j ≤ L) :
    2 * pair w (fun i j => z i * z j * V i j) ≤ L * mean w (fun i => (z i)^2) := by
  let a := mean w (fun i => (z i)^2)
  have step (i j : I) :
      4 * (z i * z j * V i j) ≤
        L * ((z i)^2 * 1 + 1 * (z j)^2 + 2 * (z i * z j)) := by
    by_cases h : 0 ≤ z i * z j
    · have h₁ := mul_le_mul_of_nonneg_left (hV i j).2 h
      have h₂ := mul_nonneg hL (sq_nonneg (z i - z j))
      nlinarith only [h₁, h₂]
    · have h₁ := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (hV i j).1
      have h₂ := mul_nonneg hL (sq_nonneg (z i + z j))
      nlinarith only [h₁, h₂]
  have h := pair_mono w _ _ hw step
  have right :
      pair w (fun i j => L * ((z i)^2 * 1 + 1 * (z j)^2 + 2 * (z i * z j))) =
        L * (a + a) := by
    rw [pair_scale w L, pair_add, pair_add, pair_scale w 2]
    rw [pair_separate w (fun i => (z i)^2) (fun _ => 1),
      pair_separate w (fun _ => 1) (fun i => (z i)^2), pair_separate w z z,
      mean_const w hn, hz]
    simp only [mul_one, one_mul, mul_zero, add_zero, a]
  rw [pair_scale, right] at h
  change 2 * pair w _ ≤ L * a
  linarith only [h]

/-- The row means are affine in the centered marked vacancy.
The coefficient is (m-1)/m when the diagonal has been filled by the grand mean. -/
theorem tilt_expansion (w z : I → ℝ) (V : I → I → ℝ) (v c u : ℝ)
    (hn : ∑ i, w i = 1) (hz : mean w z = 0) (hs : ∀ i j, V i j = V j i)
    (hrow : ∀ i, mean w (V i) = v + c * z i) :
    pair w (fun i j => (u - z i) * (u - z j) * V i j) =
      u^2*v - 2*u*c*mean w (fun i => (z i)^2) +
        pair w (fun i j => z i * z j * V i j) := by
  have hmean : pair w V = v := by
    simp only [pair, hrow, mean_add, mean_const w hn, mean_scale, hz, mul_zero, add_zero]
  have hleft : pair w (fun i j => z i * V i j) = c * mean w (fun i => (z i)^2) := by
    unfold pair
    simp only [mean_scale, hrow]
    calc
      _ = mean w (fun i => v * z i + c * (z i)^2) := by
        apply congrArg (mean w)
        funext i
        ring
      _ = _ := by rw [mean_add, mean_scale, mean_scale, hz, mul_zero, zero_add]
  have hright : pair w (fun i j => z j * V i j) = c * mean w (fun i => (z i)^2) := by
    calc
      _ = pair w (fun i j => z j * V j i) := by
        apply congrArg (pair w)
        funext i j
        rw [hs i j]
      _ = pair w (fun i j => z i * V i j) := pair_transpose w (fun i j => z i * V i j)
      _ = _ := hleft
  calc
    _ = pair w (fun i j => u^2 * V i j + (-u) * (z i * V i j) +
        (-u) * (z j * V i j) + z i * z j * V i j) := by
      apply congrArg (pair w)
      funext i j
      ring
    _ = _ := by
      rw [pair_add, pair_add, pair_add, pair_scale, pair_scale, pair_scale,
        hmean, hleft, hright]
      ring

/-- Omitting the common positive normalization u², the tilt loses at least
u times the marked variance under the indicated scalar capacity bound. -/
theorem tilt_decreases (w z : I → ℝ) (V : I → I → ℝ) (v c u L : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (hz : mean w z = 0)
    (hs : ∀ i j, V i j = V j i) (hrow : ∀ i, mean w (V i) = v + c * z i)
    (hL : 0 ≤ L) (hV : ∀ i j, 0 ≤ V i j ∧ V i j ≤ L)
    (hbudget : L ≤ 2 * u * (2*c - 1)) :
    pair w (fun i j => (u - z i) * (u - z j) * V i j) ≤
      u^2*v - u*mean w (fun i => (z i)^2) := by
  rw [tilt_expansion w z V v c u hn hz hs hrow]
  have h := centered_remainder w z V L hw hn hz hL hV
  have ha : 0 ≤ mean w (fun i => (z i)^2) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hb := mul_le_mul_of_nonneg_right hbudget ha
  nlinarith only [h, hb]

#print axioms centered_remainder
#print axioms tilt_expansion
#print axioms tilt_decreases

end MathFleet.W58.MarkedVacancyTilt
