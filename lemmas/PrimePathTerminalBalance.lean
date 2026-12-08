import BranchMultiplierInterval
import BranchPathTail

/-! Exact cancellation of the Euler product along a finite supplier path. -/

namespace PrimePathTerminalBalance

open BranchPathGain BranchPathTail BranchMultiplierInterval

private theorem restore (s : Step) {p : Nat} (hp : 0 < p) :
    next s p + 1 = factor s * p := by
  have pos := Nat.mul_pos (show 0 < factor s by have := two_le_factor s; omega) hp
  change factor s * p - 1 + 1 = factor s * p
  omega

private theorem next_positive (s : Step) {p : Nat} (hp : 0 < p) : 0 < next s p := by
  have gain := Nat.mul_le_mul_left (factor s) hp
  have two := two_le_factor s
  have eqn := restore s hp
  simp only [Nat.mul_one] at gain
  omega

theorem endpoint_positive (ss : List Step) {p : Nat} (hp : 0 < p) :
    0 < endpoint p ss := by
  induction ss generalizing p with
  | nil => exact hp
  | cons s ss ih => exact ih (next_positive s hp)

/-- All internal vertices cancel. The product includes both endpoints, even
when the path has no edges. -/
theorem telescope (ss : List Step) {p : Nat} (hp : 0 < p) :
    eulerNumerator p ss * endpoint p ss =
      eulerDenominator p ss * (p + 1) * total ss := by
  induction ss generalizing p with
  | nil => simp [eulerNumerator, eulerDenominator, endpoint, total, Nat.mul_comm]
  | cons s ss ih =>
    change ((p+1) * eulerNumerator (next s p) ss) * endpoint (next s p) ss =
      (p * eulerDenominator (next s p) ss) * (p+1) * (total ss * factor s)
    rw [Nat.mul_assoc, ih (next_positive s hp), restore s hp]
    ac_rfl

/-- The cross-multiplied Euler identity is equivalent to an equality involving
only the last vertex, the product of edge multipliers and the odd-exponent
cyclotomic quotient A. The equality in this lemma also works for any supplied
factorization of X^q+1. -/
theorem balance_iff (ss : List Step) {X q A : Nat} (hX : 1 < X) (hq : 3 ≤ q)
    (hA : (X+1)*A = X^q+1) :
    (eulerNumerator (2*X-1) ss * (X^q+1) =
      eulerDenominator (2*X-1) ss * ((X+1)*X^(q-1))) ↔
    endpoint (2*X-1) ss * X^(q-2) = 2 * total ss * A := by
  let p := 2*X-1
  let v := endpoint p ss
  let D := eulerDenominator p ss
  let N := eulerNumerator p ss
  have hp : 1 < p := by dsimp [p]; omega
  have start : p+1 = 2*X := by dsimp [p]; omega
  have hv : 0 < v := endpoint_positive ss (by omega : 0 < p)
  have hD : 0 < D := euler_den_pos ss hp
  have hXpos : 0 < X := by omega
  have common : 0 < D*(X+1)*X :=
    Nat.mul_pos (Nat.mul_pos hD (Nat.succ_pos _)) hXpos
  have telescoped : N*v = D*(p+1)*total ss := telescope ss (by omega : 0 < p)
  have power : X^(q-1) = X^(q-2)*X := by
    rw [← Nat.pow_succ]
    exact congrArg (fun e => X^e) (by omega)
  have leftSide : N*(X^q+1)*v = (D*(X+1)*X) * (2*total ss*A) := by
    calc
      _ = (N*v)*((X+1)*A) := by rw [hA]; ac_rfl
      _ = _ := by rw [telescoped, start]; ac_rfl
  have rightSide : D*((X+1)*X^(q-1))*v = (D*(X+1)*X) * (v*X^(q-2)) := by
    rw [power]
    ac_rfl
  change (N*(X^q+1) = D*((X+1)*X^(q-1))) ↔ v*X^(q-2) = 2*total ss*A
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left common
      (rightSide.symm.trans ((congrArg (fun a => a*v) h.symm).trans leftSide))
  · intro h
    apply Nat.eq_of_mul_eq_mul_right hv
    exact leftSide.trans ((congrArg (fun a => (D*(X+1)*X)*a) h.symm).trans rightSide.symm)

end PrimePathTerminalBalance
