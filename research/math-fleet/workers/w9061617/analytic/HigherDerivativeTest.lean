import AdjustableDerivativeTest
import GeometricShifts

namespace Fleet687.ClassicalPairs
open Finset

/-- Finite higher derivative test expressed in the three natural scales.
The shift scale W is independent of the final loss D. This retains the final
square roots on the inverse-curvature error. -/
theorem higher_derivative_test (F : ℕ → ℝ → ℝ) {P a b r : ℕ}
    (p : 0 < P) (left : P ≤ a) (right : b ≤ 2*P)
    (cont : Continuous (F 0)) {μ λ₀ : ℝ} (μpos : 0 ≤ μ) (λpos : 0 < λ₀)
    (chain : ∀ k x, x ∈ Set.Icc (a:ℝ) b → HasDerivAt (F k) (F (k+1) x) x)
    (slope : ∀ x ∈ Set.Icc (a:ℝ) b, |F (1+r) x| ≤ μ)
    (curvature : (∀ x ∈ Set.Icc (a:ℝ) b, λ₀ ≤ F (2+r) x) ∨
      (∀ x ∈ Set.Icc (a:ℝ) b, F (2+r) x ≤ -λ₀))
    {W D : ℝ} (w : 0 < W) (small : W ≤ 1) (wd : W ≤ D)
    (endpoint : 1/(P:ℝ) ≤ W^(2^r))
    (leading : μ/(P*Real.sqrt λ₀) ≤ D^(2^r) * W^(2^r-1))
    (inverse : (1/(P*Real.sqrt λ₀))*W^(2^r-1) ≤ D^(2^r)) :
    ‖∑ n ∈ Icc a b, cisPhase (F 0 n)‖ / P ≤ (17+126*(2:ℝ)^r)*D := by
  have pp : 0 < (P:ℝ) := by exact_mod_cast p
  have λs := Real.sqrt_pos.2 λpos
  have wp (k : ℕ) : W^k ≤ D^k := pow_le_pow_left₀ w.le wd k
  have fits (i : ℕ) (ir : i < r) : ((W^(2^i))⁻¹)^2 ≤ (P:ℝ) := by
    have poworder : 2^(i+1) ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) ir
    have ordered := pow_le_pow_of_le_one w.le small poworder
    have num : (P:ℝ)⁻¹ ≤ W^(2^(i+1)) := by simpa only [one_div] using endpoint.trans ordered
    calc
      _ = (W^(2^(i+1)))⁻¹ := by rw [pow_succ (2:ℕ) i,pow_mul,inv_pow]
      _ ≤ ((P:ℝ)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr pp) num
      _ = _ := inv_inv _
  obtain ⟨H,hH,hHP,diagonal,posprod,invprod⟩ := choose_geometric_shifts w small fits
  let E := W^(2^r-1)
  let C := (2:ℝ)^r
  have epos : 0 < E := pow_pos w _
  have cpos : 0 ≤ C := pow_nonneg (by norm_num) _
  have front : ((36*μ/Real.sqrt λ₀)/P)*(∏ i ∈ range r, Real.sqrt (H i)) ≤
      (36*C)*D^(2^r) := by
    calc
      _ ≤ ((36*μ/Real.sqrt λ₀)/P)*(C/E) := mul_le_mul_of_nonneg_left posprod (by positivity)
      _ = (36*C)*(μ/(P*Real.sqrt λ₀)/E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ epos).2 leading) (by positivity)
  have back : ((90/Real.sqrt λ₀)/P)*(∏ i ∈ range r, 2/Real.sqrt (H i)) ≤
      (90*C)*D^(2^r) := by
    calc
      _ ≤ ((90/Real.sqrt λ₀)/P)*(C*E) := mul_le_mul_of_nonneg_left invprod (by positivity)
      _ = (90*C)*((1/(P*Real.sqrt λ₀))*E) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left inverse (by positivity)
  have result := adjustable_derivative_test F H p left right hH hHP cont μpos λpos chain slope
    curvature (w.le.trans wd) (fun i hi ↦ (diagonal i hi).trans (wp _))
    (B:=17+126*C) (by nlinarith [front,back,endpoint.trans (wp (2^r))])
  rw [max_eq_right (by linarith : (8:ℝ) ≤ 17+126*C),
      max_eq_right (by linarith : (1:ℝ) ≤ 17+126*C)] at result
  exact result

#print axioms higher_derivative_test
end Fleet687.ClassicalPairs
