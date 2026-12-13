import Mathlib

namespace Erdos552

open scoped BigOperators

/-- Integer cap for the two nonnegative summands of the signed-distance ledger. -/
theorem quantized_rectangle_entry_cap (b c k s : ℤ)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hk : 1 ≤ k)
    (hs : s = b + k*c) (hlt : s < 2*k) : c ≤ 1 := by
  by_contra! h
  have hc2 : 0 ≤ c-2 := by omega
  nlinarith [mul_nonneg (show 0 ≤ k by omega) hc2]

/-- A rectangle with mean three halves cannot have an integer cap of one
except at nonnegligible error. -/
theorem quantized_rectangle_mean_gap (m v e : ℝ)
    (hlo : (3/2)*m-e ≤ v) (hhi : v ≤ m+e) :
    m ≤ 4*e := by linarith

/-- The half-integer rounding loss for an arbitrary fixed offset. -/
theorem quantized_rectangle_shift (sigma a : ℝ) :
    sigma^2 + 2*(a-1)*sigma - 2*(a-1)*(sigma+1/2)
      = sigma^2-(a-1) := by ring

/-- Symmetric nonnegative kernel with constant row sum: its quadratic
form is at most its row sum times the squared norm. -/
theorem quantized_rectangle_kernel_budget
    {ι : Type*} [Fintype ι]
    (p f : ι → ℝ) (K : ι → ι → ℝ) (beta : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hK : ∀ i j, 0 ≤ K i j)
    (hsym : ∀ i j, K i j = K j i)
    (hrow : ∀ i, (∑ j, p j * K i j) = beta) :
    (∑ i, ∑ j, p i * p j * K i j * (2*f i*f j))
      ≤ 2*beta * ∑ i, p i * (f i)^2 := by
  classical
  have hpoint : ∀ i j, p i * p j * K i j * (2*f i*f j)
      ≤ p i * p j * K i j * ((f i)^2+(f j)^2) := by
    intro i j
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (f i-f j)])
      (mul_nonneg (mul_nonneg (hp i) (hp j)) (hK i j))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ => Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun j _ => hpoint i j))
  have hfirst : (∑ i, ∑ j, p i * p j * K i j * (f i)^2)
      = beta * ∑ i, p i * (f i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    calc
      (∑ j, p i * p j * K i j * (f i)^2)
          = (p i * (f i)^2) * ∑ j, p j * K i j := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring
      _ = beta * (p i * (f i)^2) := by rw [hrow i]; ring
  have hsecond : (∑ i, ∑ j, p i * p j * K i j * (f j)^2)
      = (∑ i, ∑ j, p i * p j * K i j * (f i)^2) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j i]
    ring
  have hsplit : (∑ i, ∑ j, p i * p j * K i j * ((f i)^2+(f j)^2))
      = (∑ i, ∑ j, p i * p j * K i j * (f i)^2) +
        (∑ i, ∑ j, p i * p j * K i j * (f j)^2) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [hsplit, hsecond, hfirst] at hsum
  linarith

/-- A nonnegative covariance eigenvalue with the quadratic kernel
budget cannot exceed the constant row sum. -/
theorem quantized_rectangle_covariance_cap (x beta : ℝ)
    (hx : 0 ≤ x) (h : x^2 ≤ beta*x) : x ≤ beta ∨ x = 0 := by
  by_cases hz : x = 0
  · exact Or.inr hz
  · left
    have hp : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
    by_contra! hh
    nlinarith [mul_pos hp (sub_pos.mpr hh)]

/-- Trace budget for the covariance, with loss of mass permitted. -/
theorem quantized_rectangle_rank_budget
    {ι : Type*} [Fintype ι] (c : ι → ℝ) (L beta : ℝ)
    (hL : L ≤ ∑ i, c i) (hc : ∀ i, c i ≤ beta) :
    L ≤ (Fintype.card ι : ℝ)*beta := by
  have h : (∑ i, c i) ≤ ∑ _i : ι, beta :=
    Finset.sum_le_sum fun i _ => hc i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

/-- Rank three at shift two is incompatible with the signed trace
and both covariance caps. -/
theorem quantized_rectangle_rank_three
    (x y z u v w : ℝ)
    (hx : x ≤ 1) (hy : y ≤ 1) (hz : z ≤ 1)
    (ht : -3/2 ≤ x+y+z)
    (hU : u ≤ 5/4) (hV : v ≤ 5/4) (hW : w ≤ 5/4)
    (hu : u ≤ x^2) (hv : v ≤ y^2) (hw : w ≤ z^2)
    (hL : 15/4 ≤ u+v+w) : False := by
  have hux : 5/4 ≤ x^2 := by linarith
  have hvy : 5/4 ≤ y^2 := by linarith
  have hwz : 5/4 ≤ z^2 := by linarith
  have hx' : x < -1 := by
    by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ 1-x by linarith) (show 0 ≤ 1+x by linarith)]
  have hy' : y < -1 := by
    by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ 1-y by linarith) (show 0 ≤ 1+y by linarith)]
  have hz' : z < -1 := by
    by_contra! hh
    nlinarith [mul_nonneg (show 0 ≤ 1-z by linarith) (show 0 ≤ 1+z by linarith)]
  linarith

/-- Shift-three diagonal residues imply an integer rank bound. -/
theorem quantized_rectangle_shift_three_rank (j r : ℕ)
    (h : ((4*j+3 : ℕ) : ℝ)/4 ≤ (r : ℝ)/4) :
    4*j+3 ≤ r := by
  have hh : ((4*j+3 : ℕ) : ℝ) ≤ (r : ℝ) := by linarith
  exact_mod_cast hh

#print axioms Erdos552.quantized_rectangle_entry_cap
#print axioms Erdos552.quantized_rectangle_mean_gap
#print axioms Erdos552.quantized_rectangle_shift
#print axioms Erdos552.quantized_rectangle_kernel_budget
#print axioms Erdos552.quantized_rectangle_covariance_cap
#print axioms Erdos552.quantized_rectangle_rank_budget
#print axioms Erdos552.quantized_rectangle_rank_three
#print axioms Erdos552.quantized_rectangle_shift_three_rank

end Erdos552
