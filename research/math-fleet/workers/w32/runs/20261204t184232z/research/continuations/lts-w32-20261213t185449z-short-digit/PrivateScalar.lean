import Mathlib

namespace W32PrivateScalar

open scoped BigOperators

theorem local_norm_mod (w q x y u v : ℤ) :
    q ∣ ((w*x+q*u)^2+(w*y+q*v)^2)-w^2*(x^2+y^2) := by
  refine ⟨2*w*x*u+2*w*y*v+q*(u^2+v^2), ?_⟩
  ring

theorem vertical_circle (x y z : ℤ)
    (h : x^2+y^2=x^2+z^2) : y=z ∨ y = -z := by
  have hp : (y-z)*(y+z)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hp with h1 | h2
  · left
    linarith
  · right
    linarith

theorem diagonal_circle (x y u v : ℤ)
    (hs : x+y=u+v) (hn : x^2+y^2=u^2+v^2) :
    (x=u ∧ y=v) ∨ (x=v ∧ y=u) := by
  have hp : (x-u)*(x-v)=0 := by
    have h1 : y=u+v-x := by linarith
    rw [h1] at hn
    nlinarith only [hn]
  rcases mul_eq_zero.mp hp with h1 | h2
  · left
    have hx : x=u := by linarith
    exact ⟨hx, by linarith⟩
  · right
    have hx : x=v := by linarith
    exact ⟨hx, by linarith⟩

theorem square_plus_one (k l : ℤ) (hk : 0≤k) (hl : 0≤l)
    (h : k^2=l^2+1) : k=1 ∧ l=0 := by
  have hlt : l<k := by
    by_contra! hle
    have hp := mul_nonneg (sub_nonneg.mpr hle) (show 0≤l+k by linarith)
    nlinarith only [hp,h]
  have hstep : l+1≤k := by omega
  have hp := mul_nonneg (show 0≤k-(l+1) by linarith) (show 0≤k+l+1 by linarith)
  have hl0 : l=0 := by nlinarith only [hp,h,hl]
  subst l
  have hh : (k-1)*(k+1)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp hh with h1 | h2
  · exact ⟨by linarith, rfl⟩
  · omega

theorem side_three_product : (2:ℕ)^171 < 3^108 := by decide

theorem strip_moment_lower (q : ℝ) (hq : 3 ≤ q) :
    (1:ℝ)/36 ≤ (5/12)*(1-1/q^2)-(7/6)*(q-1)/q^2-1/(4*q) := by
  have hq0 : 0 < q := by linarith
  have hn : 0 ≤ (q-3)*(14*q-9)/(36*q^2) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  calc
    (1:ℝ)/36 ≤ 1/36+(q-3)*(14*q-9)/(36*q^2) := by linarith
    _ = _ := by
      field_simp [ne_of_gt hq0]
      ring

theorem weighted_line_average {ι : Type*} [Fintype ι]
    (lam counts : ι → ℝ) (K : ℝ)
    (hl : ∀ i, 0≤lam i) (hs : ∑ i, lam i = 1)
    (hc : ∀ i, counts i ≤ 2*K) :
    ∑ i, lam i*counts i ≤ 2*K := by
  classical
  calc
    ∑ i, lam i*counts i ≤ ∑ i, lam i*(2*K) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hl i)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

theorem capacity_weight (m r lam : ℝ) (hr : 0<r) (hm : m≤r)
    (hl : 0≤lam) : m*(lam/r) ≤ lam := by
  calc
    m*(lam/r) ≤ r*(lam/r) := mul_le_mul_of_nonneg_right hm (div_nonneg hl hr.le)
    _ = lam := by field_simp [ne_of_gt hr]

end W32PrivateScalar

#print axioms W32PrivateScalar.local_norm_mod
#print axioms W32PrivateScalar.vertical_circle
#print axioms W32PrivateScalar.diagonal_circle
#print axioms W32PrivateScalar.square_plus_one
#print axioms W32PrivateScalar.side_three_product
#print axioms W32PrivateScalar.strip_moment_lower
#print axioms W32PrivateScalar.weighted_line_average
#print axioms W32PrivateScalar.capacity_weight
