import RamseyProfileCovariance
import RamseyProportionalVandermonde
import Mathlib.Data.Nat.Choose.Vandermonde

namespace Erdos77PascalModel

open Finset Finset.Nat

private theorem cross_step (A A' B B' U V K : ℕ) (positive : 0<K)
    (left : A'*K=A*U) (right : B'*K=B*V) (uv : U≤V) : A'*B≤A*B' := by
  apply Nat.le_of_mul_le_mul_right _ positive
  calc
    A'*B*K = (A'*K)*B := by ac_rfl
    _ = (A*B)*U := by rw [left]; ac_rfl
    _ ≤ (A*B)*V := Nat.mul_le_mul_left _ uv
    _ = A*(B'*K) := by rw [right]; ac_rfl
    _ = A*B'*K := (Nat.mul_assoc ..).symm

private theorem row_product_step (a b i : ℕ) :
    (a.choose (i+1)*b.choose (i+1))*((i+1)*(i+1)) =
      (a.choose i*b.choose i)*((a-i)*(b-i)) := by
  calc
    _ = (a.choose (i+1)*(i+1))*(b.choose (i+1)*(i+1)) := by ac_rfl
    _ = _ := by simp only [Nat.choose_succ_right_eq]; ac_rfl

private theorem offset_slopes (n r i : ℕ) (hr : 0<r) :
    (n-r-i)*(n+1-i)≤(n-i)*(n-i) := by
  by_cases h : i<n
  · let x := n-i-1
    have hi : n-r-i≤x := by dsimp [x]; omega
    have h1 : n+1-i=x+2 := by dsimp [x]; omega
    have h2 : n-i=x+1 := by dsimp [x]; omega
    calc
      _ ≤ x*(n+1-i) := Nat.mul_le_mul_right _ hi
      _ ≤ _ := by rw [h1,h2]; nlinarith only
  · rw [show n-r-i=0 by omega,Nat.zero_mul]
    exact Nat.zero_le _

/-- The shifted/central binomial mass ratio decreases with the summation index.
The cross-multiplied formulation includes all zero coefficients. -/
theorem binomial_profile_order (n r : ℕ) (positive : 0<r) (i j : ℕ) (ij : i≤j) :
    ((n-r).choose j*(n+1).choose j)*(n.choose i*n.choose i) ≤
    ((n-r).choose i*(n+1).choose i)*(n.choose j*n.choose j) := by
  let X := fun m => (n-r).choose m*(n+1).choose m
  let Y := fun m => n.choose m*n.choose m
  change X j*Y i≤X i*Y j
  have one (u : ℕ) : X (u+1)*Y u≤X u*Y (u+1) :=
    cross_step _ _ _ _ _ _ ((u+1)*(u+1)) (Nat.mul_pos (by omega) (by omega))
      (row_product_step (n-r) (n+1) u) (row_product_step n n u) (offset_slopes n r u positive)
  by_cases jn : n<j
  · have h : (n-r).choose j=0 := Nat.choose_eq_zero_of_lt (by omega)
    change ((n-r).choose j*_)*_≤_
    rw [h,Nat.zero_mul,Nat.zero_mul]
    exact Nat.zero_le _
  · have chain : ∀ m, i≤m → m≤n → X m*Y i≤X i*Y m := by
      intro m im
      induction m, im using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ m im ih =>
        intro mn
        have p := Nat.choose_pos (show m≤n by omega)
        apply Nat.le_of_mul_le_mul_right _ (show 0<Y m from Nat.mul_pos p p)
        calc
          X (m+1)*Y i*Y m = (X (m+1)*Y m)*Y i := by ac_rfl
          _ ≤ (X m*Y (m+1))*Y i := Nat.mul_le_mul_right _ (one m)
          _ = (X m*Y i)*Y (m+1) := by ac_rfl
          _ ≤ (X i*Y m)*Y (m+1) := Nat.mul_le_mul_right _ (ih (by omega))
          _ = _ := by ac_rfl
    exact chain j ij (by omega)

private theorem off_diagonal_mass (n r : ℕ) (size : r≤n) :
    (∑ i∈range (n+1),(n-r).choose i*(n+1).choose i) = (2*n+1-r).choose (n-r) := by
  have cut : range (n-r+1) ⊆ range (n+1) := range_mono (by omega)
  calc
    _ = ∑ i∈range (n-r+1),(n-r).choose i*(n+1).choose i := by
      symm
      apply sum_subset cut
      intro i hi out
      have z : (n-r).choose i=0 := Nat.choose_eq_zero_of_lt (by
        have h : ¬i<n-r+1 := fun h => out (Finset.mem_range.mpr h)
        omega)
      rw [z,Nat.zero_mul]
    _ = ((n+1)+(n-r)).choose (n-r) := by
      rw [Nat.add_choose_eq,sum_antidiagonal_eq_sum_range_succ_mk]
      apply sum_congr rfl
      intro i hi
      change (n-r).choose i*(n+1).choose i=(n+1).choose i*(n-r).choose (n-r-i)
      rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hi),Nat.mul_comm]
    _ = _ := by rw [show n+1+(n-r)=2*n+1-r by omega]

/-- Every decreasing integer reweighting meets a stronger version of the actual
threefold and fourfold jump inequalities, even at offsets growing up to n/2. -/
theorem uniform_weighted_proportional (w : ℕ → ℕ) (anti : ∀ i j, i≤j → w j≤w i)
    (n r : ℕ) (positive : 0<r) (size : 2*r≤n) :
    2*(∑ i∈range (n+1),w i*(n.choose i*n.choose i)) ≤
      3^r*(∑ i∈range (n+1),w i*((n-r).choose i*(n+1).choose i)) := by
  let W := ∑ i∈range (n+1),w i*(n.choose i*n.choose i)
  let V := ∑ i∈range (n+1),w i*((n-r).choose i*(n+1).choose i)
  have covariance := decreasing_reweight (range (n+1)) w
    (fun i => (n-r).choose i*(n+1).choose i) (fun i => n.choose i*n.choose i)
    anti (binomial_profile_order n r positive)
  change W*(∑ i∈range (n+1),(n-r).choose i*(n+1).choose i) ≤
    V*(∑ i∈range (n+1),n.choose i*n.choose i) at covariance
  have diag : (∑ i∈range (n+1),n.choose i*n.choose i)=(2*n).choose n := by
    simpa only [sq] using Nat.sum_range_choose_sq n
  rw [diag,off_diagonal_mass n r (by omega)] at covariance
  have mass := proportional_vandermonde_shift n r positive size
  change 2*W≤3^r*V
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (show n≤2*n by omega))
  calc
    2*W*(2*n).choose n = W*(2*(2*n).choose n) := by ac_rfl
    _ ≤ W*(3^r*(2*n+1-r).choose (n-r)) := Nat.mul_le_mul_left _ mass
    _ = 3^r*(W*(2*n+1-r).choose (n-r)) := by ac_rfl
    _ ≤ 3^r*(V*(2*n).choose n) := Nat.mul_le_mul_left _ covariance
    _ = _ := (Nat.mul_assoc ..).symm

end Erdos77PascalModel

#print axioms Erdos77PascalModel.binomial_profile_order
#print axioms Erdos77PascalModel.uniform_weighted_proportional
