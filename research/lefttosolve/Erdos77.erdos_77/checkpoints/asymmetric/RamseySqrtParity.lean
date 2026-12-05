prelude
import RamseySqrtAlgebra

namespace Erdos77Sqrt

/-- The entire budget available for the squared row error. -/
def slack (a b x : Int) : Int := (a-b)^2 - 3*x*(x-2*(a+b))

/-- The row error at blue degree e and total degree x. -/
def rowError (a b x e : Int) : Int := 3*x-(a-b)-6*e

/-- Every possible row error square is congruent to the scalar slack modulo 12. -/
theorem row_error_congruence (a b x e : Int) :
    (rowError a b x e)^2 - slack a b x =
      12*(x*(x-a)-e*(3*x-(a-b))+3*e*e) := by
  have two (u : Int) : 2*u = u+u := by omega
  have three (u : Int) : 3*u = u+u+u := by omega
  have six (u : Int) : 6*u = 3*u+3*u := by omega
  have twelve (u : Int) : 12*u = 6*u+6*u := by omega
  unfold rowError slack
  simp only [Int.pow_succ, Int.pow_zero, Int.mul_one, two, three, six, twelve, Int.sub_eq_add_neg,
    Int.neg_add, Int.neg_neg, Int.mul_add, Int.mul_neg, Int.mul_comm]
  omega

private theorem small_square {t : Int} (hl : -3 ≤ t) (hu : t ≤ 2) : t^2 ≤ 9 := by
  have h : t = -3 ∨ t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases h with h|h|h|h|h|h <;> subst t <;> decide

/-- The nearest integral degree always fits whenever the scalar slack is nonnegative. -/
theorem nearest_degree_fits (a b x : Int) (h : 0 ≤ slack a b x) :
    let e := (3*x-(a-b)+3)/6
    (rowError a b x e)^2 ≤ slack a b x := by
  let e := (3*x-(a-b)+3)/6
  have he : -3 ≤ rowError a b x e ∧ rowError a b x e ≤ 2 := by
    unfold rowError
    dsimp only [e]
    omega
  have small := small_square he.1 he.2
  have cong := row_error_congruence a b x e
  change (rowError a b x e)^2 ≤ slack a b x
  omega

/-- Restricting the signed degree by parity alone can never exclude an additional
integer order after the scalar inequality has been checked. -/
theorem parity_only_iff (a b x : Int) :
    0 ≤ slack a b x ↔ ∃ e : Int, (rowError a b x e)^2 ≤ slack a b x := by
  constructor
  · intro h
    exact ⟨_, nearest_degree_fits a b x h⟩
  · rintro ⟨e,h⟩
    exact Int.le_trans (Int.sq_nonneg _) h

/-- At the largest scalar-admissible order there is always a pair of nonnegative
degrees summing to x that fits the row error, before imposing graph-specific degree caps. -/
theorem degree_pair_at_endpoint (a b : Nat) :
    let x := endpoint a b
    ∃ d e : Nat, d+e=x ∧
      (3*((d:Int)-(e:Int))-((a:Int)-(b:Int)))^2 ≤ slack a b x := by
  let x := endpoint a b
  have hx : a+b ≤ x := by dsimp only [x, endpoint]; omega
  have hscalar := (sharp_endpoint a b).1
  have hq : 0 ≤ slack a b x := by
    unfold slack
    change 3*(x:Int)*((x:Int)-2*((a:Int)+(b:Int))) ≤ ((a:Int)-(b:Int))^2 at hscalar
    omega
  let e : Int := (3*(x:Int)-((a:Int)-(b:Int))+3)/6
  have he : 0 ≤ e ∧ e ≤ (x:Int) := by dsimp only [e]; omega
  have hblue : ((e.toNat : Nat):Int) = e := by omega
  have hred : (((x-e.toNat : Nat)):Int) = (x:Int)-e := by omega
  refine ⟨x-e.toNat, e.toNat, by omega, ?_⟩
  have fit := nearest_degree_fits (a:Int) (b:Int) (x:Int) hq
  change (rowError a b x e)^2 ≤ slack a b x at fit
  have herr : 3*((((x-e.toNat:Nat)):Int)-((e.toNat:Nat):Int))-((a:Int)-(b:Int)) =
      rowError a b x e := by unfold rowError; omega
  rw [herr]
  exact fit

end Erdos77Sqrt

#print axioms Erdos77Sqrt.row_error_congruence
#print axioms Erdos77Sqrt.nearest_degree_fits
#print axioms Erdos77Sqrt.parity_only_iff
#print axioms Erdos77Sqrt.degree_pair_at_endpoint
