import Mathlib

namespace Erdos552

/-- Dot product of two oriented unit differences, written by endpoint labels. -/
def residualEdgeDot {α : Type*} [DecidableEq α] (a b c d : α) : ℤ :=
  (if a = c then 1 else 0) - (if a = d then 1 else 0) -
  (if b = c then 1 else 0) + (if b = d then 1 else 0)

theorem residual_edges_disjoint_of_orthogonal {α : Type*} [DecidableEq α]
    (a b c d : α) (hab : a ≠ b) (hcd : c ≠ d)
    (h : residualEdgeDot a b c d = 0) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  by_cases hac : a = c <;> by_cases had : a = d <;>
    by_cases hbc : b = c <;> by_cases hbd : b = d <;>
    simp_all [residualEdgeDot] <;> omega

theorem residual_edges_meet_of_nonzero_dot {α : Type*} [DecidableEq α]
    (a b c d : α) (h : residualEdgeDot a b c d ≠ 0) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  by_cases hac : a = c <;> by_cases had : a = d <;>
    by_cases hbc : b = c <;> by_cases hbd : b = d <;>
    simp_all [residualEdgeDot]

set_option maxHeartbeats 2000000 in
theorem residual_orthogonal_star_impossible {α : Type*} [DecidableEq α]
    (a b c d e f g h : α)
    (hcd : c ≠ d) (hef : e ≠ f) (hgh : g ≠ h)
    (h1 : residualEdgeDot a b c d ≠ 0)
    (h2 : residualEdgeDot a b e f ≠ 0)
    (h3 : residualEdgeDot a b g h ≠ 0)
    (h12 : residualEdgeDot c d e f = 0)
    (h13 : residualEdgeDot c d g h = 0)
    (h23 : residualEdgeDot e f g h = 0) : False := by
  have m1 := residual_edges_meet_of_nonzero_dot a b c d h1
  have m2 := residual_edges_meet_of_nonzero_dot a b e f h2
  have m3 := residual_edges_meet_of_nonzero_dot a b g h h3
  have d12 := residual_edges_disjoint_of_orthogonal c d e f hcd hef h12
  have d13 := residual_edges_disjoint_of_orthogonal c d g h hcd hgh h13
  have d23 := residual_edges_disjoint_of_orthogonal e f g h hef hgh h23
  rcases m1 with u | u | u | u <;> rcases m2 with v | v | v | v <;>
    rcases m3 with w | w | w | w <;> simp_all

/-- Row mass bound used for the positive off-diagonal defect. -/
theorem residual_row_positive_mass (E M T : ℤ)
    (hM : 0 ≤ M) (hME : 2*M ≤ E) (hT : 2*T = 2*M^2-E) :
    4*T ≤ E*(E-2) := by
  have h : 0 ≤ (E-2*M)*(E+2*M) := mul_nonneg (by omega) (by omega)
  nlinarith

/-- Summed defect bound over nonzero rows of energy at least two. -/
theorem residual_positive_mass_budget {ι : Type*} [Fintype ι]
    (e : ι → ℤ) (B : ℤ) (hE : ∀ i, 2 ≤ e i)
    (hB : (∑ i, (e i-2)) ≤ B) :
    (∑ i, e i*(e i-2)) ≤ (B+2)*B := by
  classical
  have hnonneg : 0 ≤ ∑ i, (e i-2) := Finset.sum_nonneg (fun i _ => by have := hE i; omega)
  have hpoint (i : ι) : e i ≤ B+2 := by
    have hi : e i-2 ≤ ∑ j, (e j-2) :=
      Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hE j)) (Finset.mem_univ i)
    omega
  calc
    (∑ i, e i*(e i-2)) ≤ ∑ i, (B+2)*(e i-2) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hpoint i) (sub_nonneg.mpr (hE i)))
    _ = (B+2)*(∑ i, (e i-2)) := by rw [Finset.mul_sum]
    _ ≤ (B+2)*B := mul_le_mul_of_nonneg_left hB (by omega)

/-- Good cells can lose at most twice the excess energy from the matching. -/
theorem residual_unpaired_budget (rBad unmatched B : ℤ)
    (h1 : 2*rBad ≤ B) (h2 : unmatched ≤ B+rBad) :
    rBad+unmatched ≤ 2*B := by omega

/-- The small-minority signed correction is absorbed by the rounded bound. -/
theorem residual_block_minority (k p m : ℤ)
    (hp : 0 ≤ p) (hm : 0 ≤ m) (hpk : p ≤ k-14) (hmk : m ≤ k-14) :
    k*|p-m| ≤ k*(p+m)-2*p*m-28*min p m := by
  rcases le_total m p with h | h
  · rw [abs_of_nonneg (by omega : 0 ≤ p-m), min_eq_right h]
    have H : 0 ≤ m*(k-14-p) := mul_nonneg hm (by omega)
    nlinarith
  · rw [abs_of_nonpos (by omega : p-m ≤ 0), min_eq_left h]
    have H : 0 ≤ p*(k-14-m) := mul_nonneg hp (by omega)
    nlinarith

end Erdos552

#print axioms Erdos552.residual_edges_disjoint_of_orthogonal
#print axioms Erdos552.residual_edges_meet_of_nonzero_dot
#print axioms Erdos552.residual_orthogonal_star_impossible
#print axioms Erdos552.residual_row_positive_mass
#print axioms Erdos552.residual_positive_mass_budget
#print axioms Erdos552.residual_unpaired_budget
#print axioms Erdos552.residual_block_minority
