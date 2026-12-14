import Mathlib

namespace Erdos552

theorem cross_extreme_edge_split (u v b c : ℝ)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hb : 0 ≤ b) (hc : 0 ≤ c) :
    u*(b+c)*v ≤ u*b+v*c := by
  have h₁ := mul_le_mul_of_nonneg_left hv1 (mul_nonneg hu hb)
  have h₂ := mul_le_mul_of_nonneg_left hu1 (mul_nonneg hv hc)
  nlinarith

theorem cross_extreme_edge_sum {ι : Type*} (s : Finset ι) (u v b c : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1)
    (hv : ∀ i ∈ s, 0 ≤ v i ∧ v i ≤ 1)
    (hb : ∀ i ∈ s, 0 ≤ b i)
    (hc : ∀ i ∈ s, 0 ≤ c i) :
    (∑ i ∈ s, u i*(b i+c i)*v i) ≤ ∑ i ∈ s, (u i*b i+v i*c i) := by
  apply Finset.sum_le_sum
  intro i hi
  exact cross_extreme_edge_split _ _ _ _ (hu i hi).1 (hu i hi).2 (hv i hi).1 (hv i hi).2 (hb i hi) (hc i hi)

theorem cross_extreme_half_moments (P Q Vp Vm : ℝ)
    (h : P*Q + (Vp+Vm)/2 ≤ (P+Q)/4) :
    2*(Vp+Vm) ≤ (P+Q)-(P+Q)^2+(P-Q)^2 := by nlinarith

theorem cross_extreme_general_moments (a m M P Q Vp Vm : ℝ)
    (hmm : m*M = a*(1-a)) (hm1 : m ≤ a) (hm2 : m ≤ 1-a)
    (hVp : 0 ≤ Vp) (hVm : 0 ≤ Vm)
    (h : P*Q+(1-a)*Vm+a*Vp ≤ a*(1-a)*(P+Q)) :
    m*(Vp+Vm) ≤ m*M*(P+Q)-P*Q := by
  rw [← hmm] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hm1) hVp,
    mul_nonneg (sub_nonneg.mpr hm2) hVm]

theorem cross_extreme_two_planes (k m A V : ℝ)
    (hV : 2*V ≤ A-A^2+m^2)
    (h₁ : k+m ≤ 1+V-A) (h₂ : k+m ≤ 3/4+2*V) :
    k+m ≤ 1-A/2-A^2/2+m^2/2 ∧ k+m ≤ 3/4+A-A^2+m^2 := by
  constructor <;> linarith

theorem cross_extreme_nearest_root (k m A z : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1/2) (hz : 2 ≤ z) (hz1 : z ≤ 3)
    (hz2 : z^2 = 7+4*m^2)
    (h₁ : k+m ≤ 1-A/2-A^2/2+m^2/2)
    (h₂ : k+m ≤ 3/4+A-A^2+m^2) :
    k+m ≤ z-7/4 := by
  let R : ℝ := (3-z)/2
  have hR : 0 ≤ R := by dsimp [R]; linarith
  have hR1 : R ≤ 1/2 := by dsimp [R]; linarith
  have hR2 : R^2-3*R+1/2-m^2 = 0 := by dsimp [R]; nlinarith
  have hRz : 2*R = 3-z := by dsimp [R]; ring
  rcases le_total A R with h | h
  · have hmono : A-A^2 ≤ R-R^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1-A-R by linarith)]
    nlinarith
  · have hmono : A^2 ≥ R^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ A+R by linarith)]
    nlinarith

theorem cross_extreme_nearest_sqrt (k m A V : ℝ)
    (hA : 0 ≤ A) (hA1 : A ≤ 1/2) (hm : -1/2 ≤ m) (hm1 : m ≤ 1/2)
    (hV : 2*V ≤ A-A^2+m^2)
    (h₁ : k+m ≤ 1+V-A) (h₂ : k+m ≤ 3/4+2*V) :
    k+m ≤ Real.sqrt (7+4*m^2)-7/4 := by
  let z : ℝ := Real.sqrt (7+4*m^2)
  have hnon : 0 ≤ 7+4*m^2 := by positivity
  have hz2 : z^2 = 7+4*m^2 := Real.sq_sqrt hnon
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hm2 : m^2 ≤ 1/4 := by
    nlinarith [mul_nonneg (show 0 ≤ m+1/2 by linarith) (show 0 ≤ 1/2-m by linarith)]
  have hz : 2 ≤ z := by nlinarith
  have hz1 : z ≤ 3 := by nlinarith
  obtain ⟨hp,hq⟩ := cross_extreme_two_planes k m A V hV h₁ h₂
  exact cross_extreme_nearest_root k m A z hA hA1 hz hz1 hz2 hp hq

theorem cross_extreme_general_central (k H m M A R V : ℝ)
    (hm : 0 < m) (hsum : m+M = 1)
    (hA : 0 ≤ A) (hA1 : A ≤ 2*m*M)
    (hR : 0 ≤ R) (hR1 : R ≤ 2*m*M)
    (hR2 : R^2 = 4*m*((1+M)*R-m*M))
    (hV : 4*m*V ≤ 4*m*M*A-A^2)
    (h₁ : k ≤ H+V-A) (h₂ : k ≤ H-m*M+2*V) :
    k ≤ H+m*M-2*R := by
  have hM : M = 1-m := by linarith
  subst M
  have hm4 : 0 < 4*m := by positivity
  have hp : 4*m*(k-H) ≤ -4*m*m*A-A^2 := by
    nlinarith [mul_le_mul_of_nonneg_left h₁ hm4.le]
  have hq : 4*m*(k-H) ≤ -4*m*m*(1-m)+8*m*(1-m)*A-2*A^2 := by
    nlinarith [mul_le_mul_of_nonneg_left h₂ hm4.le]
  have hscaled : 4*m*k ≤ 4*m*(H+m*(1-m)-2*R) := by
    rcases le_total A R with h | h
    · have hmono : 8*m*(1-m)*A-2*A^2 ≤ 8*m*(1-m)*R-2*R^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 4*m*(1-m)-A-R by linarith)]
      nlinarith
    · have hmono : -4*m*m*A-A^2 ≤ -4*m*m*R-R^2 := by
        have hnon : 0 ≤ 4*m*m+A+R := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr h) hnon]
      nlinarith
  by_contra! hbad
  nlinarith [mul_pos hm4 (sub_pos.mpr hbad)]

end Erdos552

#print axioms Erdos552.cross_extreme_edge_split
#print axioms Erdos552.cross_extreme_edge_sum
#print axioms Erdos552.cross_extreme_half_moments
#print axioms Erdos552.cross_extreme_general_moments
#print axioms Erdos552.cross_extreme_two_planes
#print axioms Erdos552.cross_extreme_nearest_root
#print axioms Erdos552.cross_extreme_nearest_sqrt
#print axioms Erdos552.cross_extreme_general_central
