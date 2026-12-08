module
prelude
public import RamseyFieldEditDensity
public import Init.Data.Int.Pow

@[expose] public section

namespace Erdos77FactorRigidity

open Lean.Grind Erdos77Universality

/-- An explicit power form of edit rigidity on every binary size scale.
For k=O(log N) and r=o(log N), the admissible integer m tends to infinity,
so the exponent loss 1/m tends to zero. -/
theorem any_field_edit_power {V K : Type} [Field K] (R : V → V → Bool) (sym : ∀ x y,R x y=R y x)
    (M : V → V → K) (r k : Nat) (rank : FactorRankAtMost r M) (S : List V)
    (cap : ∀ c T, Mono R c S T → T.length≤k) (kp : 0<k)
    (s m : Nat) (order : 2^s≤S.length) (mp : 0<m) (budget : (k.log2+1+r)*m≤s) :
    S.length^(2*m-1) ≤ (2*errorCount R M S+S.length)^m := by
  let N := S.length
  let B := r+k*2^r
  let Q := 2*errorCount R M S+S.length
  have finite : N^2≤B*Q := any_field_edit_density R sym M r k rank S cap
  have base : k<2^(k.log2+1) := (Nat.log2_lt (Nat.ne_of_gt kp)).mp (Nat.lt_succ_self _)
  have first : B≤2^(k.log2+1+r) := by
    rw [Nat.pow_add]
    exact Nat.le_trans (Erdos77MatrixPivots.simplify_pivot_order B r k (Nat.le_refl _))
      (Nat.mul_le_mul_right _ base)
  have orderB : B^m≤N := by
    have h := Nat.pow_le_pow_left first m
    rw [← Nat.pow_mul] at h
    exact Nat.le_trans h (Nat.le_trans (Nat.pow_le_pow_right (by decide) budget) order)
  have powered := Nat.pow_le_pow_left finite m
  rw [← Nat.pow_mul,Nat.mul_pow] at powered
  have rhs := Nat.le_trans powered (Nat.mul_le_mul_right (Q^m) orderB)
  rw [show 2*m=(2*m-1)+1 by omega,Nat.pow_succ,Nat.mul_comm (N^(2*m-1))] at rhs
  exact Nat.le_of_mul_le_mul_left rhs (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) order)

end Erdos77FactorRigidity

#print axioms Erdos77FactorRigidity.any_field_edit_power
