import Mathlib

namespace W57.PointedAcceleration

/-- Crossed diameter bounds control the distance between chord midpoints.
Coordinates x,y are the sum of the two displacement vectors, a,b their
difference, and m,n the midpoint difference. -/
theorem crossed_midpoint_bound (D x y a b m n : ℝ)
    (hs : x^2+y^2+a^2+b^2 = 4*D^2)
    (h₁ : (m+x/2)^2+(n+y/2)^2 ≤ D^2)
    (h₂ : (m-x/2)^2+(n-y/2)^2 ≤ D^2) :
    4*(m^2+n^2) ≤ a^2+b^2 := by
  nlinarith

/-- The separating half-unit projection bounds the total nonnegative
diameter stress from below. -/
theorem pointed_mass {ι : Type*} (s : Finset ι)
    (w p : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hp : ∀ i ∈ s, 1/2 ≤ p i) :
    (1/2 : ℝ)*(∑ i ∈ s, w i) ≤ ∑ i ∈ s, w i * p i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    (1/2 : ℝ)*w i = w i*(1/2) := by ring
    _ ≤ w i*p i := mul_le_mul_of_nonneg_left (hp i hi) (hw i hi)

/-- Interchange the cut and chord sums, with a general incidence matrix. -/
theorem incidence_reassociate {ι κ : Type*} (E : Finset ι) (J : Finset κ)
    (w : ι → ℝ) (I : ι → κ → ℝ) (a : κ → ℝ) :
    (∑ e ∈ E, w e * (∑ j ∈ J, I e j * (a j)^2)) =
      ∑ j ∈ J, (∑ e ∈ E, w e * I e j) * (a j)^2 := by
  calc
    _ = ∑ e ∈ E, ∑ j ∈ J, (w e * I e j) * (a j)^2 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ j ∈ J, ∑ e ∈ E, (w e * I e j) * (a j)^2 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_mul]

/-- Some positive crossing weight on a moving cut makes the total
weighted incidence energy strictly positive. -/
theorem weighted_incidence_positive {ι κ : Type*} (E : Finset ι) (J : Finset κ)
    (w : ι → ℝ) (I : ι → κ → ℝ) (a : κ → ℝ)
    (hw : ∀ e ∈ E, 0 ≤ w e)
    (hI : ∀ e ∈ E, ∀ j ∈ J, 0 ≤ I e j)
    (hp : ∃ e ∈ E, ∃ j ∈ J, 0 < w e ∧ 0 < I e j ∧ a j ≠ 0) :
    0 < ∑ e ∈ E, w e * (∑ j ∈ J, I e j * (a j)^2) := by
  obtain ⟨e, he, j, hj, hwe, hij, haj⟩ := hp
  have hn : ∀ f ∈ E, 0 ≤ ∑ k ∈ J, I f k * (a k)^2 := by
    intro f hf
    apply Finset.sum_nonneg
    intro k hk
    exact mul_nonneg (hI f hf k hk) (sq_nonneg _)
  have hpos : 0 < ∑ k ∈ J, I e k * (a k)^2 := by
    have hh : I e j * (a j)^2 ≤ ∑ k ∈ J, I e k * (a k)^2 :=
      Finset.single_le_sum (fun k hk => mul_nonneg (hI e he k hk) (sq_nonneg _)) hj
    exact lt_of_lt_of_le (mul_pos hij (sq_pos_of_ne_zero haj)) hh
  have hh : w e * (∑ k ∈ J, I e k * (a k)^2) ≤
      ∑ f ∈ E, w f * (∑ k ∈ J, I f k * (a k)^2) :=
    Finset.single_le_sum (fun f hf => mul_nonneg (hw f hf) (hn f hf)) he
  exact lt_of_lt_of_le (mul_pos hwe hpos) hh

/-- The strict stress budget, in full finite-sum form. This is the
algebraic contradiction to the strict-acceleration separating stress. -/
theorem strict_stress_gap {ι κ : Type*} (E : Finset ι) (J : Finset κ)
    (w q : ι → ℝ) (I : ι → κ → ℝ) (a mu : κ → ℝ) (c : ℝ)
    (hw : ∀ e ∈ E, 0 ≤ w e)
    (hq : ∀ e ∈ E, q e ≤ c * (∑ j ∈ J, I e j * (a j)^2))
    (hm : ∀ j ∈ J, (1/2 : ℝ) * (∑ e ∈ E, w e * I e j) ≤ mu j)
    (hc : c < 1/2)
    (hp : 0 < ∑ e ∈ E, w e * (∑ j ∈ J, I e j * (a j)^2)) :
    (∑ e ∈ E, w e * q e) < ∑ j ∈ J, mu j * (a j)^2 := by
  calc
    _ ≤ ∑ e ∈ E, c * (w e * (∑ j ∈ J, I e j * (a j)^2)) := by
      apply Finset.sum_le_sum
      intro e he
      calc
        w e * q e ≤ w e * (c * (∑ j ∈ J, I e j * (a j)^2)) :=
          mul_le_mul_of_nonneg_left (hq e he) (hw e he)
        _ = _ := by ring
    _ = c * (∑ e ∈ E, w e * (∑ j ∈ J, I e j * (a j)^2)) := by
      rw [Finset.mul_sum]
    _ < (1/2 : ℝ) * (∑ e ∈ E, w e * (∑ j ∈ J, I e j * (a j)^2)) :=
      mul_lt_mul_of_pos_right hc hp
    _ = ∑ j ∈ J, ((1/2 : ℝ) * (∑ e ∈ E, w e * I e j)) * (a j)^2 := by
      rw [incidence_reassociate E J w I a, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (hm j hj) (sq_nonneg _)

/-- The perpendicular component estimate implies the claimed speed bound. -/
theorem neutral_projection_bound (beta eta M V P : ℝ)
    (hb : 0 < beta) (h₁ : beta*V ≤ P) (h₂ : P ≤ eta*M) :
    V ≤ eta*M/beta := by
  apply (le_div_iff₀ hb).2
  linarith

/-- With beta=20*sqrt(r)/D, the narrow-angle energy coefficient is at
most one quarter, using eta<=10/D. Cleared-denominator form. -/
theorem quarter_budget (D eta r beta : ℝ)
    (hD : 0 < D) (he : 0 ≤ eta) (hr : 0 ≤ r)
    (hb : 0 < beta) (hη : D*eta ≤ 10)
    (hβ : (D*beta)^2 = 400*r) :
    eta^2*r/beta^2 ≤ 1/4 := by
  have hη' : (D*eta)^2 ≤ 100 := by
    have hpos : 0 ≤ D*eta := mul_nonneg hD.le he
    nlinarith [mul_nonneg (sub_nonneg.mpr hη) (show 0 ≤ 10+D*eta by linarith)]
  have hβpos : 0 < beta^2 := by positivity
  apply (div_le_iff₀ hβpos).2
  have hmul := mul_le_mul_of_nonneg_right hη' hr
  have hh : D^2*(eta^2*r) ≤ D^2*(beta^2/4) := by
    nlinarith [hmul, hβ]
  have hD2 : 0 < D^2 := by positivity
  have hcancel := le_of_mul_le_mul_left hh hD2
  linarith

end W57.PointedAcceleration
