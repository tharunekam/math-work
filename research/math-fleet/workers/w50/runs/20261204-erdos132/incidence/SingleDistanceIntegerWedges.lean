import SingleDistanceCodegrees

namespace Erdos132.SingleDistanceCodegrees

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.PinnedIncidences (neighbors deg column twice_multiplicity)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

/-- The product of two consecutive integers cannot be negative. -/
private theorem discrete_tangent (d q : ℕ) : (2*q+1)*d ≤ d^2 + q*(q+1) := by
  rcases le_or_gt d q with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith only [Nat.zero_le k,Nat.zero_le (k^2)]
  · obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    rw [eq]
    simp only [Nat.succ_eq_add_one]
    nlinarith only [Nat.zero_le k,Nat.zero_le (k^2)]

/-- The integer degree second moment bounds every individual length class.
Choosing q next to the square root of 2(n−1) gives the strongest bound in
this family. The multiplied inequality also holds at q = 0. -/
theorem integer_wedge (A : Finset Plane) (d : ℝ) (q : ℕ) :
    4*q*pairMultiplicity A d ≤ A.card * (2*(A.card-1) + q*(q+1)) := by
  classical
  have localBound (x : Plane) : (2*q)*deg A x d ≤
      (neighbors A x d).offDiag.card + q*(q+1) := by
    let S := neighbors A x d
    have eq : S.offDiag.card + S.card = S.card^2 := by
      rw [offDiag_card,pow_two,Nat.sub_add_cancel (Nat.le_mul_self _)]
    change (2*q)*S.card ≤ S.offDiag.card + q*(q+1)
    nlinarith only [eq,discrete_tangent S.card q]
  have summed : (2*q)*(∑ x ∈ A, deg A x d) ≤
      (∑ x ∈ A, (neighbors A x d).offDiag.card) + A.card*(q*(q+1)) := by
    calc
      _ = ∑ x ∈ A, (2*q)*deg A x d := by rw [Finset.mul_sum]
      _ ≤ ∑ x ∈ A, ((neighbors A x d).offDiag.card + q*(q+1)) :=
        Finset.sum_le_sum fun x _ => localBound x
      _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul]
  have degreeSum := (column A d).trans (twice_multiplicity A d)
  have offDiag : A.offDiag.card = A.card*(A.card-1) := by
    rw [offDiag_card,Nat.mul_sub]
    simp
  have upper := ordered_wedges A d
  rw [offDiag] at upper
  rw [degreeSum] at summed
  nlinarith only [summed,upper]

theorem multiplicity_le_integer_cap (A : Finset Plane) (d : ℝ) (q : ℕ) (hq : 0 < q) :
    pairMultiplicity A d ≤ (A.card * (2*(A.card-1) + q*(q+1))) / (4*q) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 4*q)).mpr
  simpa only [Nat.mul_comm (pairMultiplicity A d)] using integer_wedge A d q

end Erdos132.SingleDistanceCodegrees
#print axioms Erdos132.SingleDistanceCodegrees.integer_wedge
#print axioms Erdos132.SingleDistanceCodegrees.multiplicity_le_integer_cap
