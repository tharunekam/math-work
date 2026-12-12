import Mathlib

namespace Erdos552

/-- Completing the square in the signed-distance identity, without commutativity. -/
theorem signed_distance_square_ring {R : Type*} [Ring R] (A F J D : R)
    (h : A*A+A = D+J-F) :
    (2*A+1)^2 = 4*D+4*J-4*F+1 := by
  calc
    (2*A+1)^2 = 4*(A*A+A)+1 := by noncomm_ring
    _ = _ := by rw [h]; noncomm_ring

/-- The trace of the splitting sectors must supply the remaining trace. -/
theorem signed_distance_trace_mass {ι : Type*} (S : Finset ι)
    (b : ι → ℝ) (n p M : ℝ)
    (htr : ∑ i ∈ S, b i = n-p)
    (hb : ∀ i ∈ S, b i ≤ M) :
    n-p ≤ (S.card : ℝ)*M := by
  calc
    n-p = ∑ i ∈ S, b i := htr.symm
    _ ≤ ∑ i ∈ S, M := Finset.sum_le_sum hb
    _ = _ := by simp

/-- At square degrees, the whole bounded interval of integral contrast eigenvalues
    has nonsquare discriminant. -/
theorem signed_distance_square_gap (t e l x : ℤ)
    (ht : e+1 ≤ t) (he : 0 ≤ e)
    (hl1 : -e-1 ≤ l) (hl2 : l ≤ e-1) :
    x^2 ≠ 4*t^2-3-4*l := by
  have ht1 : 1 ≤ t := by omega
  have hlo : (2*t-1)^2 < 4*t^2-3-4*l := by nlinarith
  have hhi : 4*t^2-3-4*l < (2*t+1)^2 := by nlinarith
  have hn : ∀ y : ℤ, 0 ≤ y → y^2 = 4*t^2-3-4*l → False := by
    intro y hy hyq
    have h1 : 2*t-1 < y := by
      by_contra! h
      have hh := mul_nonneg (show 0 ≤ 2*t-1-y by omega)
        (show 0 ≤ 2*t-1+y by omega)
      nlinarith
    have h2 : y < 2*t+1 := by
      by_contra! h
      have hh := mul_nonneg (show 0 ≤ y-(2*t+1) by omega)
        (show 0 ≤ y+(2*t+1) by omega)
      nlinarith
    have heq : y = 2*t := by omega
    rw [heq] at hyq
    have hh : 4*l = -3 := by nlinarith
    omega
  intro h
  by_cases hx : 0 ≤ x
  · exact hn x hx h
  · exact hn (-x) (by omega) (by nlinarith)

/-- If the two contrast eigenvalues are t and -(t+1) and trace is zero,
    their total multiplicity is divisible by 2t+1. -/
theorem signed_distance_contrast_div (t a m : ℤ)
    (h : t*a-(t+1)*(m-a)=0) : (2*t+1) ∣ m := by
  refine ⟨2*a-m, ?_⟩
  nlinarith

theorem signed_distance_lower_div_nine (d t s r m : ℤ)
    (hd : d=t*(t+1)) (hs : 2*s=d) (hr : r=2*d+1)
    (hm : m=r*(s-1)) (hdiv : (2*t+1) ∣ m) :
    (2*t+1) ∣ 9 := by
  rcases hdiv with ⟨w,hw⟩
  have hi : 16*m+9=(4*d+1)*(4*d-7) := by
    calc
      16*m+9 = 8*r*(2*s-2)+9 := by rw [hm]; ring
      _ = _ := by rw [hs,hr]; ring
  have hj : 4*d+1=(2*t+1)^2 := by nlinarith
  refine ⟨(2*t+1)*(4*d-7)-16*w, ?_⟩
  calc
    9 = (4*d+1)*(4*d-7)-16*m := by linarith
    _ = _ := by rw [hj,hw]; ring

theorem signed_distance_lower_class (d t : ℤ)
    (hd : d=t*(t+1)) (ht : 2 ≤ t) (hdiv : (2*t+1) ∣ 9) :
    d=20 := by
  rcases hdiv with ⟨w,hw⟩
  have hp : 5 ≤ 2*t+1 := by omega
  have hwpos : 0 < w := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 2*t+1 by omega) h
    linarith
  have hw1 : w=1 := by
    by_contra! h
    have hw2 : 2 ≤ w := by omega
    have hmul := mul_le_mul hp hw2 (by norm_num) (show 0 ≤ 2*t+1 by omega)
    linarith
  rw [hw1,mul_one] at hw
  have ht4 : t=4 := by omega
  rw [ht4] at hd
  norm_num at hd
  exact hd

theorem signed_distance_upper_div_four (d s r : ℤ)
    (hs : d=2*(s-1)) (h : d^2=s*(r-1)) : s ∣ 4 := by
  refine ⟨r-1-4*s+8, ?_⟩
  rw [hs] at h
  nlinarith

theorem signed_distance_upper_class (s : ℤ)
    (hs : 3 ≤ s) (h : s ∣ 4) : s=4 := by
  rcases h with ⟨w,hw⟩
  have hwpos : 0 < w := by
    by_contra! hn
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s by omega) hn
    linarith
  have hw1 : w=1 := by
    by_contra! hn
    have hw2 : 2 ≤ w := by omega
    have hh := mul_le_mul hs hw2 (by norm_num) (show 0 ≤ s by omega)
    linarith
  rw [hw1,mul_one] at hw
  omega

end Erdos552

#print axioms Erdos552.signed_distance_square_ring
#print axioms Erdos552.signed_distance_trace_mass
#print axioms Erdos552.signed_distance_square_gap
#print axioms Erdos552.signed_distance_contrast_div
#print axioms Erdos552.signed_distance_lower_div_nine
#print axioms Erdos552.signed_distance_lower_class
#print axioms Erdos552.signed_distance_upper_div_four
#print axioms Erdos552.signed_distance_upper_class
