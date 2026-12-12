import Mathlib

namespace W57.MixedMoments

/-- Finite scalar Cauchy bound, via the nonnegative quadratic form. -/
theorem finite_cauchy {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i)^2 ≤ (∑ i ∈ s, (a i)^2) * (∑ i ∈ s, (b i)^2) := by
  let A := ∑ i ∈ s, (a i)^2
  let B := ∑ i ∈ s, (b i)^2
  let Z := ∑ i ∈ s, a i * b i
  change Z^2 ≤ A*B
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i hi => sq_nonneg _)
  by_cases hzero : B = 0
  · have hb : ∀ i ∈ s, b i = 0 := by
      intro i hi
      have h : (b i)^2 ≤ B := Finset.single_le_sum (fun j hj => sq_nonneg _) hi
      rw [hzero] at h
      nlinarith [sq_nonneg (b i)]
    have hz : Z = 0 := by
      dsimp [Z]
      apply Finset.sum_eq_zero
      intro i hi
      rw [hb i hi, mul_zero]
    rw [hz, hzero]
    norm_num
  · have hpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hzero)
    have h : 0 ≤ ∑ i ∈ s, (B*a i-Z*b i)^2 :=
      Finset.sum_nonneg (fun i hi => sq_nonneg _)
    have hidentity : (∑ i ∈ s, (B*a i-Z*b i)^2) =
        B^2*A-2*B*Z*Z+Z^2*B := by
      calc
        _ = ∑ i ∈ s, (B^2*(a i)^2-(2*B*Z)*(a i*b i)+Z^2*(b i)^2) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hidentity] at h
    have hh : 0 ≤ B*(A*B-Z^2) := by nlinarith
    by_contra! hn
    have hneg : A*B-Z^2 < 0 := sub_neg.mpr hn
    exact (not_lt_of_ge hh) (mul_neg_of_pos_of_neg hpos hneg)

/-- Removing the longitudinal row gives the exact transverse dot product
on its kernel, and the residual squared norm bounds neutral velocity. -/
theorem residual_bound {ι : Type*} (s : Finset ι) (a p q : ι → ℝ) (c rho : ℝ)
    (hp : ∑ i ∈ s, a i*p i = 0)
    (hr : ∑ i ∈ s, (q i-c*p i)^2 ≤ rho) :
    (∑ i ∈ s, a i*q i)^2 ≤ rho*(∑ i ∈ s, (a i)^2) := by
  have he : (∑ i ∈ s, a i*(q i-c*p i)) = ∑ i ∈ s, a i*q i := by
    calc
      _ = ∑ i ∈ s, (a i*q i-c*(a i*p i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hp, mul_zero, sub_zero]
  have h := finite_cauchy s a (fun i => q i-c*p i)
  rw [he] at h
  calc
    _ ≤ (∑ i ∈ s, (a i)^2)*(∑ i ∈ s, (q i-c*p i)^2) := h
    _ ≤ (∑ i ∈ s, (a i)^2)*rho :=
      mul_le_mul_of_nonneg_left hr (Finset.sum_nonneg (fun i hi => sq_nonneg _))
    _ = _ := by ring

/-- Weighted residual on a neutral longitudinal row, using positive
square roots of the incidence weights. -/
theorem weighted_residual_bound {ι : Type*} (s : Finset ι) (a p q g : ι → ℝ)
    (c rho : ℝ) (hg : ∀ i ∈ s, 0 < g i)
    (hp : ∑ i ∈ s, a i*p i = 0)
    (hr : ∑ i ∈ s, (q i/g i-c*(p i/g i))^2 ≤ rho) :
    (∑ i ∈ s, a i*q i)^2 ≤ rho*(∑ i ∈ s, (g i*a i)^2) := by
  have hprod (x : ι → ℝ) :
      (∑ i ∈ s, (g i*a i)*(x i/g i)) = ∑ i ∈ s, a i*x i := by
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [ne_of_gt (hg i hi)]
  have hp' : ∑ i ∈ s, (g i*a i)*(p i/g i) = 0 := by
    rw [hprod p, hp]
  have h := residual_bound s (fun i => g i*a i) (fun i => p i/g i)
    (fun i => q i/g i) c rho hp' hr
  rw [hprod q] at h
  exact h

/-- A strict residual bound gives strict energy gain at positive energy. -/
theorem strict_weighted_gain (X E rho : ℝ) (hE : 0 < E) (hr : rho < 1)
    (h : X ≤ rho*E) : X < E := by
  calc
    X ≤ rho*E := h
    _ < 1*E := mul_lt_mul_of_pos_right hr hE
    _ = E := one_mul E

/-- Weighted two-coordinate determinant, with inverse weights x and y. -/
theorem weighted_two_cut (p₁ p₂ q₁ q₂ x y : ℝ) :
    (x*p₁^2+y*p₂^2)*(x*q₁^2+y*q₂^2)-
      (x*p₁*q₁+y*p₂*q₂)^2 = x*y*(p₁*q₂-p₂*q₁)^2 := by ring

/-- The transverse balance fixes the ray-entry dot product for every
oblique covector whose contact-direction coordinate is one. -/
theorem oblique_balance (mu X Y t : ℝ) (hx : X = mu) (hy : Y = 0) :
    X+t*Y = mu := by rw [hx, hy, mul_zero, add_zero]

/-- Coarse constants cancel separately in each family. The pivot family
has zero constant; a nonpivot family has zero signed amplitude sum. -/
theorem coarse_cancel {κ ι : Type*} (F : Finset κ) (S : κ → Finset ι)
    (a p q : κ → ι → ℝ) (p0 q0 : κ → ℝ) (c : ℝ)
    (h : ∀ f ∈ F, (q0 f-c*p0 f)*(∑ j ∈ S f, a f j) = 0) :
    (∑ f ∈ F, ∑ j ∈ S f, a f j*(q f j-c*p f j)) =
      ∑ f ∈ F, ∑ j ∈ S f, a f j*((q f j-q0 f)-c*(p f j-p0 f)) := by
  apply Finset.sum_congr rfl
  intro f hf
  calc
    _ = (∑ j ∈ S f, a f j*((q f j-q0 f)-c*(p f j-p0 f))) +
        (q0 f-c*p0 f)*(∑ j ∈ S f, a f j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by rw [h f hf, add_zero]

/-- A common coefficient error bound gives an inverse-weight budget. -/
theorem uniform_weighted_error {ι : Type*} (s : Finset ι)
    (a err g : ι → ℝ) (eps : ℝ) (hg : ∀ i ∈ s, 0 < g i)
    (he : ∀ i ∈ s, (err i/g i)^2 ≤ eps^2*(1/g i)^2) :
    (∑ i ∈ s, a i*err i)^2 ≤
      eps^2*(∑ i ∈ s, (1/g i)^2)*(∑ i ∈ s, (g i*a i)^2) := by
  have hprod : (∑ i ∈ s, (g i*a i)*(err i/g i)) = ∑ i ∈ s, a i*err i := by
    apply Finset.sum_congr rfl
    intro i hi
    field_simp [ne_of_gt (hg i hi)]
  have hs : (∑ i ∈ s, (err i/g i)^2) ≤ eps^2*(∑ i ∈ s, (1/g i)^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum he
  have hc := finite_cauchy s (fun i => g i*a i) (fun i => err i/g i)
  rw [hprod] at hc
  calc
    _ ≤ (∑ i ∈ s, (g i*a i)^2)*(∑ i ∈ s, (err i/g i)^2) := hc
    _ ≤ (∑ i ∈ s, (g i*a i)^2)*(eps^2*(∑ i ∈ s, (1/g i)^2)) :=
      mul_le_mul_of_nonneg_left hs (Finset.sum_nonneg (fun i hi => sq_nonneg _))
    _ = _ := by ring

/-- The two explicit threshold terms each consume at most one quarter. -/
theorem separated_budget (C B L r : ℝ) (hB : 0 < B)
    (h1 : 4*C^2*L ≤ B^2) (h2 : 16*C^2*r ≤ B^3) :
    C^2/B^2*(L+4*r/B) ≤ 1/2 := by
  have hL : C^2*L/B^2 ≤ 1/4 := (div_le_iff₀ (pow_pos hB 2)).2 (by linarith)
  have hr : 4*C^2*r/B^3 ≤ 1/4 := (div_le_iff₀ (pow_pos hB 3)).2 (by linarith)
  calc
    _ = C^2*L/B^2 + 4*C^2*r/B^3 := by field_simp [ne_of_gt hB] <;> ring
    _ ≤ 1/2 := by linarith

end W57.MixedMoments
