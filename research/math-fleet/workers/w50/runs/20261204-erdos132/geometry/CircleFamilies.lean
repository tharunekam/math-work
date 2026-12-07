import Mathlib

namespace Erdos132.CircleFamilies

open Finset
open scoped BigOperators

/-- Equal constant and amplitude in a two-circle chord formula force both radii to be one. -/
theorem equal_circle_parameters (r t : ℝ) (hr : 0 < r)
    (hsum : r^2 + t^2 = 2) (hprod : r*t = 1) : r = 1 ∧ t = 1 := by
  have hsq : (r-t)^2 = 0 := by nlinarith
  have hmul : (r-t)*(r-t)=0 := by nlinarith
  have heq : r=t := by
    rcases mul_eq_zero.mp hmul with h | h <;> linarith
  subst t
  have hroot : (r-1)*(r+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hroot with h | h
  · constructor <;> linarith
  · linarith

/-- The numerator of the cosine-arc curvature after clearing a positive denominator. -/
theorem curvature_numerator (a b c : ℝ) :
    b*c*(1-(a+b*c)^2) - b^2*(a+b*c)*(1-c^2) =
      b*(-a*b*c^2+(1-a^2-b^2)*c-a*b) := by ring

theorem curvature_coefficients (a b : ℝ) (hb : 0 < b)
    (hconst : -a*b = 0) (hlinear : 1-a^2-b^2=0) : a=0 ∧ b=1 := by
  have ha : a=0 := by
    rcases mul_eq_zero.mp hconst with h | h <;> linarith
  refine ⟨ha, ?_⟩
  rw [ha] at hlinear
  have hroot : (b-1)*(b+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hroot with h | h <;> linarith

/-- Involuting the old chord yields two matches apart from at most two antipodal spokes. -/
theorem old_spokes_even (edges matches exceptions : ℕ) (he : exceptions ≤ 2)
    (hm : matches ≤ 44) (hpair : 2*edges ≤ matches + exceptions) :
    edges ≤ 23 := by omega

theorem old_spokes_odd (edges matches : ℕ) (hm : matches ≤ 44)
    (hpair : 2*edges ≤ matches) : edges ≤ 22 := by omega

/-- Add the edge costs of distinct popular labels. The cost can be shared across
different geometric families only after assigning each label to one family. -/
theorem popular_cost {ι : Type*} (P : Finset ι) (cost : ι → ℕ)
    (k available : ℕ) (hp : ∀ i ∈ P, k+1 ≤ cost i)
    (hbudget : ∑ i ∈ P, cost i ≤ available) : P.card*(k+1) ≤ available := by
  calc
    P.card*(k+1) = ∑ _i ∈ P, (k+1) := by simp
    _ ≤ ∑ i ∈ P, cost i := Finset.sum_le_sum hp
    _ ≤ available := hbudget

/-- A budget inequality for the union of the old chord and disjoint spoke palettes. -/
theorem rare_lower_bound (D loss rare popular k available : ℕ)
    (hcover : D ≤ rare+popular+loss) (hbudget : popular*(k+1) ≤ available) :
    D*(k+1) ≤ (rare+loss)*(k+1)+available := by
  calc
    D*(k+1) ≤ (rare+popular+loss)*(k+1) := Nat.mul_le_mul_right _ hcover
    _ = (rare+loss)*(k+1) + popular*(k+1) := by ring
    _ ≤ _ := Nat.add_le_add_left hbudget _

/-- Weighted edge counting in a triangulation, after summing the vertex and edge fibres. -/
theorem rank_budget (h rank sumset : ℕ) (weightedDegree edgeMass : ℕ)
    (degree : rank*h ≤ weightedDegree) (edges : weightedDegree ≤ 2*edgeMass)
    (fibres : h+edgeMass ≤ sumset) : (rank+2)*h ≤ 2*sumset := by
  calc
    (rank+2)*h = rank*h + 2*h := by ring
    _ ≤ 2*edgeMass + 2*h := by omega
    _ ≤ 2*sumset := by omega

open scoped Pointwise

/-- Freiman's rank-budget argument only needs this exact sum/quotient estimate.
The ambient group can contain torsion. -/
theorem angular_doubling {G : Type*} [CommGroup G] [DecidableEq G]
    (B : Finset G) (hne : B.Nonempty) :
    ((B*B).card : ℚ≥0) ≤
      (((B/B).card : ℚ≥0) / (B.card : ℚ≥0))^2 * (B.card : ℚ≥0) := by
  simpa only [pow_two] using Finset.pluennecke_ruzsa_inequality_pow_div hne B 2

#print axioms angular_doubling
#print axioms equal_circle_parameters
#print axioms curvature_numerator
#print axioms curvature_coefficients
#print axioms old_spokes_even
#print axioms old_spokes_odd
#print axioms popular_cost
#print axioms rare_lower_bound
#print axioms rank_budget

end Erdos132.CircleFamilies
