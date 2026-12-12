import Mathlib

namespace Erdos552

/-- One-high-two-low triangles consume two low neighbors in the local matching. -/
theorem high_class_triangle_local (d t s ell b a : ℕ)
    (hrow : ell + s = t) (hb : b ≤ ell)
    (hmatch : d+1 ≤ 2*s+b+2*a) :
    d+1+ell ≤ 2*a+2*t := by omega

theorem high_class_triangle_positive (d t ell a : ℕ)
    (hrow : d+1+ell ≤ 2*a+2*t)
    (ht : 2*t ≤ d) (hpar : 2*t < d ∨ 1 ≤ ell) :
    1 ≤ a := by omega

/-- Exact Cauchy charge, clearing the positive denominators. -/
theorem high_class_triangle_reciprocal (p x y : ℝ)
    (hx : 0 < x) (hy : 0 < y) :
    (x+y-2*p)^2 ≤ ((x-p)^2/x+(y-p)^2/y)*(x+y) := by
  have hi : ((x-p)^2/x+(y-p)^2/y)*(x+y)-(x+y-2*p)^2 =
      (p*(x-y))^2/(x*y) := by
    field_simp
    <;> ring
  have hn : 0 ≤ (p*(x-y))^2/(x*y) :=
    div_nonneg (sq_nonneg _) (mul_nonneg hx.le hy.le)
  linarith

theorem high_class_triangle_weight (p x y : ℝ)
    (hp : 49/100 ≤ p) (hx : 0 < x) (hy : 0 < y)
    (hs : x+y ≤ 52/100) :
    (2/5 : ℝ) ≤ (x-p)^2/x+(y-p)^2/y := by
  have hg : (46/100 : ℝ) ≤ 2*p-(x+y) := by linarith
  have hg2 : (46/100 : ℝ)^2 ≤ (2*p-(x+y))^2 := by
    have hm : 0 ≤ (2*p-(x+y)-46/100)*(2*p-(x+y)+46/100) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hbudget : (2/5 : ℝ)*(x+y) ≤ (x+y-2*p)^2 := by nlinarith
  have hc := high_class_triangle_reciprocal p x y hx hy
  by_contra! h
  have hh := mul_lt_mul_of_pos_right h (show 0 < x+y by linarith)
  linarith

/-- The multiplicity of a charged low endpoint cannot exceed its high degree. -/
theorem high_class_triangle_sum {ι : Type*} (S : Finset ι)
    (mult s w : ι → ℝ)
    (hm : ∀ i ∈ S, mult i ≤ s i) (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∑ i ∈ S, mult i*w i ≤ ∑ i ∈ S, s i*w i := by
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (hm i hi) (hw i hi)

theorem high_class_triangle_mass (p r m : ℝ)
    (hp : 49/100 ≤ p) (hp1 : p ≤ 1)
    (hm : m ≤ 1/50) (hr : 0 ≤ r)
    (hrow : r ≤ p*(1/2-p)+m*p*(1-p)) :
    p ≤ 51/100 ∧ r ≤ 1/100 := by
  have hp0 : 0 < p := by linarith
  have hu : m*p*(1-p) ≤ (1/50)*p*(1-p) := by
    have h := mul_le_mul_of_nonneg_right hm hp0.le
    exact mul_le_mul_of_nonneg_right h (by linarith)
  have hlin : 0 ≤ p*(1/2-p+(1/50)*(1-p)) := by nlinarith
  have hv : 0 ≤ 1/2-p+(1/50)*(1-p) := by
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg hp0 hn
    linarith
  have hp2 : p ≤ 51/100 := by linarith
  have hpv : p*(1-p) ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]
  have hpw : p*(1/2-p) ≤ 1/200 := by
    by_cases h : p ≤ 1/2
    · have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ 1/2-p by linarith)
      nlinarith
    · have h1 := mul_nonpos_of_nonneg_of_nonpos hp0.le (show 1/2-p ≤ 0 by linarith)
      linarith
  exact ⟨hp2, by nlinarith⟩

theorem high_class_triangle_variance (p k r w : ℝ)
    (hp : 49/100 ≤ p) (hp2 : p ≤ 51/100)
    (hk : 149/100 ≤ k) (hr : r ≤ 1/100)
    (hW : w ≤ p*(1-p)-p^2*(k-2*p)+2*p*r) :
    w ≤ 3/20 := by
  have hp0 : 0 ≤ p := by linarith
  have hpv : p*(1-p) ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]
  have hps : (49/100 : ℝ)^2 ≤ p^2 := by
    have hm := mul_nonneg (show 0 ≤ p-49/100 by linarith)
      (show 0 ≤ p+49/100 by linarith)
    nlinarith
  have hgap : 47/100 ≤ k-2*p := by linarith
  have hprod : (49/100 : ℝ)^2*(47/100) ≤ p^2*(k-2*p) :=
    mul_le_mul hps hgap (by norm_num) (sq_nonneg p)
  have hpr : 2*p*r ≤ 2*(51/100)*(1/100) := by
    have h1 := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*p by linarith)
    nlinarith
  linarith

theorem high_class_triangle_exception (d n h a x W : ℝ)
    (hd : 0 < d) (hn : 0 ≤ n) (hh : (49/100)*n ≤ h)
    (hcount : h ≤ a+d*x) (hcharge : (2/5)*d*a ≤ W)
    (hvar : W ≤ (3/20)*n*d) :
    n/10 ≤ d*x := by
  have ha : a ≤ (3/8)*n := by
    by_contra! ha
    have h := mul_pos hd (show 0 < a-(3/8)*n by linarith)
    nlinarith
  linarith

end Erdos552

#print axioms Erdos552.high_class_triangle_local
#print axioms Erdos552.high_class_triangle_positive
#print axioms Erdos552.high_class_triangle_reciprocal
#print axioms Erdos552.high_class_triangle_weight
#print axioms Erdos552.high_class_triangle_sum
#print axioms Erdos552.high_class_triangle_mass
#print axioms Erdos552.high_class_triangle_variance
#print axioms Erdos552.high_class_triangle_exception
