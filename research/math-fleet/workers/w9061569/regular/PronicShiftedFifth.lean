import Mathlib

namespace Erdos552
open scoped BigOperators

/-- Off-diagonal opposite signs of the closed-distance matrix have no edge between them. -/
theorem pronic_shifted_fifth_opposite_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → ℤ) (hb : ∀ i j, A i j = 0 ∨ A i j = 1)
    (i j v : ι)
    (hi : 1 - A i v - (∑ k, A i k * A k v) = 1)
    (hj : 1 - A j v - (∑ k, A j k * A k v) = -1)
    (hc : (∑ k, A j k * A k v) ≤ 1) : A i j = 0 := by
  have ha (a b : ι) : 0 ≤ A a b := by
    rcases hb a b with h | h <;> omega
  have hnon : 0 ≤ ∑ k, A i k * A k v :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (ha i k) (ha k v))
  have hi0 : (∑ k, A i k * A k v) = 0 := by
    rcases hb i v with h | h <;> omega
  have hj1 : A j v = 1 := by
    rcases hb j v with h | h <;> omega
  rcases hb i j with h | h
  · exact h
  · have hle : A i j * A j v ≤ ∑ k, A i k * A k v :=
      Finset.single_le_sum (fun k _ => mul_nonneg (ha i k) (ha k v))
        (Finset.mem_univ j)
    rw [h, hj1, hi0] at hle
    norm_num at hle

/-- Bilinear ledger for an integer column. -/
def pronicShiftBil {ι : Type*} [Fintype ι] (a : ι → ι → ℤ)
    (x y : ι → ℤ) : ℤ := ∑ i, ∑ j, a i j * x i * y j

private theorem psb_add_left {ι : Type*} [Fintype ι] (a : ι → ι → ℤ)
    (x y z : ι → ℤ) :
    pronicShiftBil a (fun i => x i + y i) z =
      pronicShiftBil a x z + pronicShiftBil a y z := by
  simp only [pronicShiftBil, mul_add, add_mul, Finset.sum_add_distrib]

private theorem psb_add_right {ι : Type*} [Fintype ι] (a : ι → ι → ℤ)
    (x y z : ι → ℤ) :
    pronicShiftBil a x (fun i => y i + z i) =
      pronicShiftBil a x y + pronicShiftBil a x z := by
  simp only [pronicShiftBil, mul_add, Finset.sum_add_distrib]

private theorem psb_sub_left {ι : Type*} [Fintype ι] (a : ι → ι → ℤ)
    (x y z : ι → ℤ) :
    pronicShiftBil a (fun i => x i - y i) z =
      pronicShiftBil a x z - pronicShiftBil a y z := by
  simp only [pronicShiftBil, mul_sub, sub_mul, Finset.sum_sub_distrib]

private theorem psb_sub_right {ι : Type*} [Fintype ι] (a : ι → ι → ℤ)
    (x y z : ι → ℤ) :
    pronicShiftBil a x (fun i => y i - z i) =
      pronicShiftBil a x y - pronicShiftBil a x z := by
  simp only [pronicShiftBil, mul_sub, Finset.sum_sub_distrib]

/-- The sign/matching ledger proves a lower bound for the shifted signed column. -/
theorem pronic_shifted_fifth_column_bound {ι : Type*} [Fintype ι]
    (a : ι → ι → ℤ) (p n b : ι → ℤ) (q u : ℤ)
    (hq : 0 ≤ q) (hu : 0 ≤ u)
    (hpp : 0 ≤ pronicShiftBil a p p)
    (hpn : pronicShiftBil a p n = 0) (hnp : pronicShiftBil a n p = 0)
    (hpb : pronicShiftBil a p b = 0) (hbp : pronicShiftBil a b p = 0)
    (hbb : pronicShiftBil a b b = 0) (hnn : pronicShiftBil a n n = q)
    (hnb : pronicShiftBil a n b = (1-u)*q)
    (hbn : pronicShiftBil a b n = (1-u)*q) :
    -q ≤ pronicShiftBil a (fun i => p i - n i + b i) (fun i => p i - n i + b i) := by
  simp only [psb_add_left, psb_add_right, psb_sub_left, psb_sub_right,
    hpn, hnp, hpb, hbp, hbb, hnn, hnb, hbn]
  nlinarith only [hpp, mul_nonneg hu hq]

/-- Subtraction of a nonnegative multiple of the first signed moment. -/
theorem pronic_shifted_fifth_graph_sign (S T L : ℝ)
    (hT : 0 ≤ T) (hS : -T ≤ S) (hL : 1 ≤ L) :
    0 ≤ S + L*T := by
  have hm := mul_nonneg (show 0 ≤ L-1 by linarith) hT
  nlinarith only [hm,hS]

/-- A quadratic of trace one gives a negative shifted fifth-moment term. -/
theorem pronic_shifted_fifth_root (x c d : ℝ) (hx : x^2-x+c=0) :
    x*(d-x^2-x)*((d-x^2-x)-(d+c)) = -2*x^2*(d-x^2-x) := by
  have h : (d-x^2-x)-(d+c) = -2*x := by linarith only [hx]
  rw [h]
  ring

/-- Exact finite spectral sector identity, without an equal-multiplicity hypothesis. -/
theorem pronic_shifted_fifth_sector {ι : Type*} [Fintype ι]
    (x : ι → ℝ) (c d : ℝ) (hx : ∀ i, (x i)^2-x i+c=0) :
    (∑ i, x i*(d-(x i)^2-x i)*((d-(x i)^2-x i)-(d+c))) =
      -2 * ∑ i, (x i)^2*(d-(x i)^2-x i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [mul_assoc] using pronic_shifted_fifth_root (x i) c d (hx i)

/-- Exact principal correction for the rank-one all-ones matrix. -/
theorem pronic_shifted_fifth_center (N w x M L : ℝ) :
    x*(M^2-L*M)+N*w*x*(2*M+N-L) =
      x*(M+N)*((M+N)-L)+(w-1)*x*N*(2*M+N-L) := by
  ring

/-- A nonnegative graph ledger forces an exceptional-sector budget. -/
theorem pronic_shifted_fifth_budget (S P E C : ℝ)
    (hS : 0 ≤ S) (heq : S=P-2*C+E) (hP : P ≤ E) :
    C ≤ E := by
  linarith

end Erdos552

#print axioms Erdos552.pronic_shifted_fifth_opposite_support
#print axioms Erdos552.pronic_shifted_fifth_column_bound
#print axioms Erdos552.pronic_shifted_fifth_graph_sign
#print axioms Erdos552.pronic_shifted_fifth_root
#print axioms Erdos552.pronic_shifted_fifth_sector
#print axioms Erdos552.pronic_shifted_fifth_center
#print axioms Erdos552.pronic_shifted_fifth_budget
