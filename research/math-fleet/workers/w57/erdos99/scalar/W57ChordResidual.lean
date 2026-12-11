import Mathlib

namespace W57.ChordResidual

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

/-- Cleared-denominator least-squares identity. -/
theorem residual_identity (P Q M c R : ℝ)
    (hc : c*P = M) (hR : R = Q-2*c*M+c^2*P) :
    P*R = P*Q-M^2 := by
  calc
    P*R = P*Q-2*(c*P)*M+(c*P)^2 := by rw [hR]; ring
    _ = _ := by rw [hc]; ring

/-- A chord with two crossing cuts: exact determinant numerator. -/
theorem two_cut_determinant (p₁ p₂ q₁ q₂ : ℝ) :
    (p₁^2+p₂^2)*(q₁^2+q₂^2)-(p₁*q₁+p₂*q₂)^2 =
      (p₁*q₂-p₂*q₁)^2 := by ring

/-- Strict local test expressed without trigonometric or division APIs. -/
theorem local_half_budget (P R N m beta delta : ℝ)
    (hP : 0 < P) (hm : 0 < m) (hbeta : 0 ≤ beta)
    (hden : m*beta^2 ≤ P)
    (hnum : N ≤ m*(m-1)*delta^2/2)
    (hgap : (m-1)*delta^2 < beta^2)
    (hR : P*R = N) : R < 1/2 := by
  have h := mul_lt_mul_of_pos_left hgap hm
  have hn : N < P/2 := by nlinarith
  by_contra! hbad
  have hmul := mul_le_mul_of_nonneg_left hbad hP.le
  nlinarith

end W57.ChordResidual
