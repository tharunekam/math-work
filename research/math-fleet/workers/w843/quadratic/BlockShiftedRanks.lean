import BlockShifted

/-! The exact finite exponent sums for the shifted prime sieve blocks. -/

namespace Fleet687.Bonferroni

open Finset Nat

theorem shifted_exponent_identity (m : ℕ) :
    3*(∑ j ∈ range (m+1), (2*shiftedOrder j)*2^((m+1)-j)) + (28+6*m) =
      26*2^(m+1) + 2*(m%2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have doubled : (∑ j ∈ range (m+1), (2*shiftedOrder j)*2^((m+1+1)-j)) =
        2*∑ j ∈ range (m+1), (2*shiftedOrder j)*2^((m+1)-j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j member
      have inside := mem_range.mp member
      rw [show (m+1+1)-j=((m+1)-j)+1 by omega, pow_succ]
      ring
    rw [sum_range_succ, doubled, show m+1+1-(m+1)=1 by omega, pow_one,
      pow_succ 2 (m+1)]
    have rank : 2*shiftedOrder (m+1)=4+2*(m/2) := by
      dsimp [shiftedOrder]
      omega
    rw [rank]
    omega

theorem shifted_tail_exponents (m : ℕ) (hm : 2 ≤ m) :
    let E := ((range m).erase 0).erase 1
    3*(∑ j ∈ E, (2*shiftedOrder j)*2^(m-j)) ≤ 8*2^m := by
  let E := ((range m).erase 0).erase 1
  have full : 3*(∑ j ∈ range m, (2*shiftedOrder j)*2^(m-j)) ≤ 26*2^m := by
    cases m with
    | zero => omega
    | succ n =>
      have identity := shifted_exponent_identity n
      omega
  have zero : 0 ∈ range m := mem_range.mpr (by omega)
  have one : 1 ∈ (range m).erase 0 :=
    mem_erase.mpr ⟨by decide, mem_range.mpr (by omega)⟩
  have remove_zero := sum_erase_add (range m)
    (fun j => (2*shiftedOrder j)*2^(m-j)) zero
  have remove_one := sum_erase_add ((range m).erase 0)
    (fun j => (2*shiftedOrder j)*2^(m-j)) one
  change (∑ j ∈ (range m).erase 0, (2*shiftedOrder j)*2^(m-j)) + 4*2^m =
    ∑ j ∈ range m, (2*shiftedOrder j)*2^(m-j) at remove_zero
  change (∑ j ∈ E, (2*shiftedOrder j)*2^(m-j)) + 4*2^(m-1) =
    ∑ j ∈ (range m).erase 0, (2*shiftedOrder j)*2^(m-j) at remove_one
  have power : (2 : ℕ)^m = 2*2^(m-1) := by
    calc
      _ = 2^((m-1)+1) := congrArg (fun n : ℕ => 2^n) (by omega)
      _ = _ := pow_succ' _ _
  change 3*(∑ j ∈ E, (2*shiftedOrder j)*2^(m-j)) ≤ 8*2^m
  omega

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.shifted_exponent_identity
#print axioms Fleet687.Bonferroni.shifted_tail_exponents
