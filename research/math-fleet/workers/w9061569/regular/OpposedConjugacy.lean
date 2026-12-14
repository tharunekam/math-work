import Mathlib

namespace Erdos552

theorem opposed_bad_path_energy (k : ℝ) (hk : 4 ≤ k) :
    k*(k^2-1)/3 ≤ (10/3)*(k*(k^2-1)/3-6*k+10) := by
  have hp : 0 ≤ 7*k^2+28*k-75 := by
    nlinarith [mul_nonneg (show 0 ≤ k-4 by linarith) (show 0 ≤ k+4 by linarith)]
  have h := mul_nonneg (show 0 ≤ k-4 by linarith) hp
  nlinarith only [h]

theorem opposed_center_excess (a z : ℝ) (ha : |a| ≤ 1) :
    max (4*(a+z)^2-4) 0 ≤ 8*|z|+4*z^2 := by
  have ha2 : a^2 ≤ 1 := by
    have h := abs_le.mp ha
    nlinarith [mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ 1+a by linarith)]
  have haz : a*z ≤ |z| := calc
    a*z ≤ |a*z| := le_abs_self _
    _ = |a| * |z| := abs_mul _ _
    _ ≤ 1 * |z| := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
    _ = |z| := one_mul _
  exact max_le (by nlinarith only [ha2,haz]) (by positivity)

theorem opposed_path_lattice_sum {ι : Type*} (S : Finset ι)
    (x : ι → ℝ) (z : ℝ) (h : ∀ i ∈ S, (x i)^2 ≤ z^2) :
    (∑ i ∈ S, (x i)^2) ≤ (S.card : ℝ)*z^2 := by
  classical
  calc
    (∑ i ∈ S, (x i)^2) ≤ ∑ _i ∈ S, z^2 := Finset.sum_le_sum h
    _ = (S.card : ℝ)*z^2 := by simp [nsmul_eq_mul]

theorem opposed_trace_cauchy {ι : Type*} (S : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ S, x i)^2 ≤ (S.card : ℝ)*(∑ i ∈ S, (x i)^2) := by
  classical
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) x

theorem opposed_factor_trace_debit {ι : Type*} (S : Finset ι) (x : ι → ℝ)
    (g M : ℝ) (hM : 0 ≤ M) (hc : (S.card : ℝ) ≤ M)
    (hg : g^2 ≤ (2*(∑ i ∈ S, x i))^2) :
    g^2*(S.card : ℝ) ≤ 4*M^2*(∑ i ∈ S, (x i)^2) := by
  classical
  have hcs := opposed_trace_cauchy S x
  have h1 : g^2 ≤ 4*(S.card : ℝ)*(∑ i ∈ S, (x i)^2) := by nlinarith only [hg,hcs]
  have hn : 0 ≤ (S.card : ℝ) := by positivity
  have h2 : 4*(S.card : ℝ)^2 ≤ 4*M^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ M+(S.card : ℝ) by linarith)]
  calc
    g^2*(S.card : ℝ) ≤ (4*(S.card : ℝ)*(∑ i ∈ S, (x i)^2))*(S.card : ℝ) :=
      mul_le_mul_of_nonneg_right h1 hn
    _ = 4*(S.card : ℝ)^2*(∑ i ∈ S, (x i)^2) := by ring
    _ ≤ 4*M^2*(∑ i ∈ S, (x i)^2) :=
      mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun i hi => sq_nonneg _)

theorem opposed_odd_quarter_gap (a k : ℤ) (ha : a % 2 = 1) :
    (1:ℝ)/4 ≤ ((a:ℝ)/2-(k:ℝ))^2 := by
  have hn : a-2*k ≠ 0 := by omega
  by_cases hs : 0 ≤ a-2*k
  · have hi : 1 ≤ a-2*k := by omega
    have hr : (1:ℝ) ≤ (a:ℝ)-2*(k:ℝ) := by exact_mod_cast hi
    nlinarith [mul_nonneg (show 0 ≤ (a:ℝ)-2*(k:ℝ)-1 by linarith)
      (show 0 ≤ (a:ℝ)-2*(k:ℝ)+1 by linarith)]
  · have hi : a-2*k ≤ -1 := by omega
    have hr : (a:ℝ)-2*(k:ℝ) ≤ -1 := by exact_mod_cast hi
    nlinarith [mul_nonneg (show 0 ≤ -(a:ℝ)+2*(k:ℝ)-1 by linarith)
      (show 0 ≤ -(a:ℝ)+2*(k:ℝ)+1 by linarith)]

theorem opposed_excess_global (n D B O G H : ℝ)
    (hn : 0 ≤ n) (hD : 0 ≤ D) (hB : 0 ≤ B) (hO : 0 ≤ O)
    (hG : D+B+O ≤ G)
    (hH : H ≤ 4*Real.sqrt (n*D)+D+(10/3)*B+O) :
    H ≤ 4*Real.sqrt (n*G)+(10/3)*G := by
  have hDG : D ≤ G := by linarith
  have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hDG hn)
  linarith

theorem opposed_gap_budget (F D O s u q a : ℝ)
    (hD : D+O ≤ F-6+5*(s+u)) (hF : F ≤ 3/2-2*a)
    (hs : s ≤ q) (hu : u ≤ q) :
    D+O ≤ 10*(q-9/20)-2*a := by linarith

theorem opposed_one_sign_excess (s c H E : ℝ)
    (h : (28/5-4*c)*s ≤ E) (hE : E ≤ 4*s+H) :
    (8/5-4*c)*s ≤ H := by linarith

theorem opposed_boundary_proportions (a b : ℝ)
    (hn : 2*a+3*b = 1) (hp : a+b = 9/20) :
    a = 7/20 ∧ b = 1/10 := by constructor <;> linarith

end Erdos552

#print axioms Erdos552.opposed_bad_path_energy
#print axioms Erdos552.opposed_center_excess
#print axioms Erdos552.opposed_path_lattice_sum
#print axioms Erdos552.opposed_trace_cauchy
#print axioms Erdos552.opposed_factor_trace_debit
#print axioms Erdos552.opposed_odd_quarter_gap
#print axioms Erdos552.opposed_excess_global
#print axioms Erdos552.opposed_gap_budget
#print axioms Erdos552.opposed_one_sign_excess
#print axioms Erdos552.opposed_boundary_proportions
