import Mathlib

namespace Erdos552

open scoped BigOperators

theorem square_top_degree_cap (D g : ℤ) (hD : 6 ≤ D)
    (hcap : (D-2)*g ≤ D^2-1) : g ≤ D+2 := by
  by_contra! hn
  have hp := mul_nonneg (show 0 ≤ D-2 by omega) (show 0 ≤ g-(D+3) by omega)
  nlinarith

theorem square_top_leave_cap (D a ell : ℤ) (ha : a = -(D-1)-ell)
    (hmin : -D-2 ≤ a) : ell ≤ 3 := by
  linarith

theorem square_top_residual_cost (D y : ℤ) (hD : 2 ≤ D)
    (hy : y ≤ -(D-2)) : (D-2)*(D-1) ≤ y*(y-1) := by
  have hp := mul_nonneg (show 0 ≤ -y-(D-2) by omega)
    (show 0 ≤ -y+(D-1) by omega)
  nlinarith

theorem square_four_class_budget_identity (D m delta j h R Q Y : ℤ)
    (hr : R+Q = -D^2+(D+1)*m+delta^2-(2*D+2)*delta-3*(D-1)*j)
    (hy : Y=(D+1)*delta-m+3*j)
    (hh : 2*h=D^2-m+delta-3*j) :
    R-Y-2*h-(D-2)*(D-1)*j+Q =
      (D+3)*m-2*D^2+delta^2-(3*D+4)*delta-(D^2-1)*j := by
  linear_combination hr - hy - hh

theorem square_four_class_centered_identity (D m delta j R Q : ℤ)
    (hr : R+Q = -D^2+(D+1)*m+delta^2-(2*D+2)*delta-3*(D-1)*j) :
    D^2*((D+1)*m-D^2) - (2*(D+1)*delta*(D^2-m)+(2*D+1)*delta^2+m^2
      +3*D^2*(D-1)*j+6*j*((D+1)*delta-m)+9*j^2)
      = D^2*(R+Q)-((D+1)*delta-m+3*j)^2 := by
  linear_combination -D^2 * hr

theorem square_four_class_small_surplus (D m delta : ℤ)
    (hD : 6 ≤ D) (hm : m ≤ 3*D) (hd : 0 ≤ delta)
    (hc : 2*(D+1)*delta*(D^2-m) ≤ D^2*((D+1)*m-D^2)) : delta ≤ 2*D := by
  have h1 : 0 ≤ D^2-2*m := by
    nlinarith [mul_nonneg (show 0 ≤ D by omega) (show 0 ≤ D-6 by omega)]
  have h2 : 0 ≤ (D+1)*delta := mul_nonneg (by omega) hd
  have h3 := mul_nonneg h1 h2
  have h4 := mul_nonneg (show 0 ≤ 3*D-m by omega) (show 0 ≤ D+1 by omega)
  have h5 := mul_nonneg (show 0 ≤ 3*D*(D+1)-m*(D+1) by nlinarith) (sq_nonneg D)
  have h6 : D^2*((D+1)*delta) ≤ D^2*(2*D^2+3*D) := by
    nlinarith only [hc,h3,h5]
  have h7 : (D+1)*delta ≤ 2*D^2+3*D := by
    exact le_of_mul_le_mul_left h6 (by positivity)
  by_contra! hn
  have h8 := mul_nonneg (show 0 ≤ delta-(2*D+1) by omega) (show 0 ≤ D+1 by omega)
  nlinarith

theorem square_four_class_top_exclusion (D m delta j : ℤ)
    (hD : 10000 ≤ D) (hm : 25*m ≤ 74*D)
    (hlo : -3*D ≤ 250*delta) (hhi : delta ≤ 2*D) (hj : 0 ≤ j)
    (hb : 0 ≤ (D+3)*m-2*D^2+delta^2-(3*D+4)*delta-(D^2-1)*j) : j=0 := by
  by_contra hn
  have hj1 : 1 ≤ j := by omega
  have h1 := mul_nonneg (show 0 ≤ D^2-1 by nlinarith) (show 0 ≤ j-1 by omega)
  have h2 := mul_nonneg (show 0 ≤ D+3 by omega) (show 0 ≤ 74*D-25*m by omega)
  have h3 := mul_nonneg (show 0 ≤ D-10000 by omega) (show 0 ≤ D by omega)
  by_cases hd : 0 ≤ delta
  · have h4 := mul_nonneg hd (show 0 ≤ 2*D-delta by omega)
    have h5 := mul_nonneg hd (show 0 ≤ D+4 by omega)
    nlinarith only [hD,hb,h1,h2,h3,h4,h5]
  · have h4 := mul_nonneg (show 0 ≤ -delta by omega) (show 0 ≤ 3*D+250*delta by omega)
    have h5 := mul_nonneg (show 0 ≤ 3*D+250*delta by omega) (show 0 ≤ 3*D by omega)
    have h6 := mul_nonneg (show 0 ≤ 3*D+250*delta by omega) (show 0 ≤ 3*D+4 by omega)
    have hs : 62500*delta^2 ≤ 9*D^2 := by nlinarith only [h4,h5]
    nlinarith only [hD,hb,h1,h2,h3,hs,h6]

theorem square_integer_young (K y : ℤ) :
    2*K*y ≤ y*(y-1)+K*(K+1) := by
  have hp : 0 ≤ (y-K)*(y-K-1) := by
    by_cases h : y ≤ K
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  nlinarith only [hp]

theorem square_integer_young_sum {ι : Type*} (M : Finset ι) (y : ι → ℤ) (K : ℤ) :
    2*K*(∑ i ∈ M, y i) ≤ (∑ i ∈ M, y i*(y i-1))+(M.card : ℤ)*K*(K+1) := by
  calc
    _ = ∑ i ∈ M, 2*K*y i := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ M, (y i*(y i-1)+K*(K+1)) :=
      Finset.sum_le_sum (fun i _ => square_integer_young K (y i))
    _ = _ := by simp [Finset.sum_add_distrib, mul_assoc]

theorem square_refined_norm_bound (Z S B m D delta K H M : ℤ)
    (hK : 0 ≤ K) (hH : H ≤ 0) (hSB : S ≤ B)
    (hz : Z=S+m-(D+2)*delta+4*H+2*M)
    (hy : 2*K*M ≤ S+K*(K+1)*m) :
    K*Z ≤ (K+1)*B+K*(K+2)*m-K*(D+2)*delta := by
  have h1 := mul_nonneg hK (show 0 ≤ -H by omega)
  have h2 := mul_nonneg (show 0 ≤ K+1 by omega) (show 0 ≤ B-S by omega)
  have h3 := congrArg (fun x : ℤ => K*x) hz
  dsimp at h3
  nlinarith only [h1,h2,h3,hy]

theorem square_hub_scaled_contradiction (D p W Z a b c : ℝ)
    (hD : 0 < D) (hp : 0 ≤ p) (hZ : 0 ≤ Z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hP : p ≤ a*D) (hN : Z ≤ b*D^2) (hW : c*D^2 ≤ W)
    (hcs : W^2 ≤ Z*p*(D+p)) (hgap : b*a*(1+a) < c^2) : False := by
  have hpp : p*(D+p) ≤ (a*D)*((1+a)*D) := by
    apply mul_le_mul hP
    · nlinarith only [hP]
    · positivity
    · positivity
  have hu : Z*p*(D+p) ≤ (b*D^2)*((a*D)*((1+a)*D)) := by
    rw [mul_assoc]
    exact mul_le_mul hN hpp (by positivity) (by positivity)
  have hw0 : 0 ≤ W := le_trans (by positivity) hW
  have hw : (c*D^2)^2 ≤ W^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hW) (show 0 ≤ W+c*D^2 by positivity)]
  have hstrict := mul_pos (sub_pos.mpr hgap) (pow_pos hD 4)
  nlinarith only [hu,hw,hcs,hstrict]

end Erdos552

#print axioms Erdos552.square_top_degree_cap
#print axioms Erdos552.square_top_leave_cap
#print axioms Erdos552.square_top_residual_cost
#print axioms Erdos552.square_four_class_budget_identity
#print axioms Erdos552.square_four_class_centered_identity
#print axioms Erdos552.square_four_class_small_surplus
#print axioms Erdos552.square_four_class_top_exclusion
#print axioms Erdos552.square_integer_young
#print axioms Erdos552.square_integer_young_sum
#print axioms Erdos552.square_refined_norm_bound
#print axioms Erdos552.square_hub_scaled_contradiction
