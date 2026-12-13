import Mathlib

namespace Erdos552

theorem rare_quad_half_gap (z : ℤ) : (1/2 : ℝ) ≤ |(z:ℝ)-3/2| := by
  by_cases hz : z ≤ 1
  · have h : (z:ℝ) ≤ 1 := by exact_mod_cast hz
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have hz' : 2 ≤ z := by omega
    have h : (2:ℝ) ≤ (z:ℝ) := by exact_mod_cast hz'
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem rare_quad_r_zero (r : ℤ) (k gamma : ℝ)
    (hk : 1 ≤ k) (hg : 0 ≤ gamma) (hg' : gamma ≤ 1)
    (he : gamma^2 = 1+k*((r:ℝ)-1/4)) : r=0 := by
  have hg2 : gamma^2 ≤ 1 := by
    nlinarith [mul_nonneg hg (show 0 ≤ 1-gamma by linarith)]
  by_contra hn
  have hr : r ≤ -1 ∨ 1 ≤ r := by omega
  rcases hr with hr | hr
  · have hr' : (r:ℝ) ≤ -1 := by exact_mod_cast hr
    have hh := mul_le_mul_of_nonneg_left
      (show (r:ℝ)-1/4 ≤ -5/4 by linarith) (show 0 ≤ k by linarith)
    nlinarith [sq_nonneg gamma]
  · have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
    have hh := mul_le_mul_of_nonneg_left
      (show (3/4:ℝ) ≤ (r:ℝ)-1/4 by linarith) (show 0 ≤ k by linarith)
    linarith

theorem rare_quad_k_three_or_four (k : ℤ) (gamma : ℝ)
    (hg : 0 ≤ gamma) (hg' : gamma ≤ 1/2)
    (he : gamma^2 = 1-(k:ℝ)/4) : k=3 ∨ k=4 := by
  have hg2 : gamma^2 ≤ 1/4 := by
    nlinarith [mul_nonneg hg (show 0 ≤ 1/2-gamma by linarith)]
  have hk0 : (3:ℝ) ≤ (k:ℝ) := by linarith
  have hk1 : (k:ℝ) ≤ 4 := by nlinarith [sq_nonneg gamma]
  have hk0' : 3 ≤ k := by exact_mod_cast hk0
  have hk1' : k ≤ 4 := by exact_mod_cast hk1
  omega

theorem rare_quad_three_capacity (gamma alpha : ℝ)
    (hg : 0 ≤ gamma) (he : gamma^2=1/4)
    (ha : alpha=1+2*(gamma-1)/3)
    (hc : alpha/4 ≤ (1-alpha)^2) : False := by
  have h : gamma=1/2 := by
    have hh : (gamma-1/2)*(gamma+1/2)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with hh | hh <;> linarith
  have ha' : alpha=2/3 := by linarith
  rw [ha'] at hc
  norm_num at hc

theorem rare_quad_pair_trace (d c x y : ℝ)
    (hs : x+y = -4) (hp : x*y = -c) :
    (d-x^2)*(c-x^2)+(d-y^2)*(c-y^2) = -16*d+256+48*c := by
  have hy : y = -4-x := by linarith
  have hc : c = -(x*y) := by linarith
  rw [hc, hy]
  ring

theorem rare_quad_pair_square (d c x y : ℝ)
    (hs : x+y = -4) (hp : x*y = -c) :
    (d-x^2)^2+(d-y^2)^2 =
      2*d^2-2*d*(16+2*c)+256+64*c+2*c^2 := by
  have hy : y = -4-x := by linarith
  have hc : c = -(x*y) := by linarith
  rw [hc, hy]
  ring

theorem rare_quad_zero_row_budget (p M : ℕ) (hp : p ≤ 2) :
    (p+2^p-1)*M ≤ 5*M := by
  interval_cases p <;> norm_num <;> omega

theorem rare_quad_psd_zero_row {ι : Type*} (Q : ι → ι → ℝ)
    (hb : ∀ i j, Q i j=0 ∨ Q i j=1)
    (hpsd : ∀ i j, 0 ≤ Q i i+Q j j-2*Q i j)
    (i : ι) (hi : Q i i=0) :
    ∀ j, Q i j=0 := by
  intro j
  rcases hb i j with hh | hh
  · exact hh
  · rcases hb j j with hj | hj <;> linarith [hpsd i j]

theorem rare_quad_psd_equal_rows {ι : Type*} (Q : ι → ι → ℝ)
    (hb : ∀ i j, Q i j=0 ∨ Q i j=1)
    (hplus : ∀ i j k, 0 ≤ Q i i+Q j j-2*Q i j+2*(Q i k-Q j k)+Q k k)
    (hminus : ∀ i j k, 0 ≤ Q i i+Q j j-2*Q i j-2*(Q i k-Q j k)+Q k k)
    (i j : ι) (hi : Q i i=1) (hj : Q j j=1) (hij : Q i j=1) :
    ∀ k, Q i k=Q j k := by
  intro k
  rcases hb i k with h1 | h1 <;>
    rcases hb j k with h2 | h2 <;>
      rcases hb k k with h3 | h3 <;>
        linarith [hplus i j k, hminus i j k]

theorem rare_quad_one_negative_psd {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ell : V →ₗ[ℝ] ℝ) (z : V)
    (hz : ell z=1)
    (hXz : ∀ v, X z v = -ell v)
    (hXsym : ∀ v w, X v w = X w v)
    (hQ : ∀ v w, Q v w = X v w+ell v*ell w)
    (hneg : ∀ v w, X v v<0 → X w w<0 → X v w=0 → False) :
    ∀ v, 0 ≤ Q v v := by
  intro v
  have hQz (w : V) : Q z w = 0 := by
    rw [hQ, hXz, hz]
    ring
  have hQz' (w : V) : Q w z = 0 := by
    rw [hQ, hXsym w z, hXz, hz]
    ring
  let w := v-ell v • z
  have hw : ell w=0 := by simp [w, hz]
  have hx : v = w+ell v • z := by simp [w]
  have hXw : 0 ≤ X w w := by
    by_contra! hn
    exact hneg z w (by rw [hXz, hz]; norm_num) hn (by rw [hXz, hw]; norm_num)
  have hQw : 0 ≤ Q w w := by
    rw [hQ, hw]
    simpa using hXw
  have heq : Q (w+ell v • z) (w+ell v • z) = Q w w := by
    simp [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hQz, hQz']
  rw [← hx] at heq
  rw [heq]
  exact hQw

end Erdos552

#print axioms Erdos552.rare_quad_half_gap
#print axioms Erdos552.rare_quad_r_zero
#print axioms Erdos552.rare_quad_k_three_or_four
#print axioms Erdos552.rare_quad_three_capacity
#print axioms Erdos552.rare_quad_pair_trace
#print axioms Erdos552.rare_quad_pair_square
#print axioms Erdos552.rare_quad_zero_row_budget
#print axioms Erdos552.rare_quad_psd_zero_row
#print axioms Erdos552.rare_quad_psd_equal_rows
#print axioms Erdos552.rare_quad_one_negative_psd
