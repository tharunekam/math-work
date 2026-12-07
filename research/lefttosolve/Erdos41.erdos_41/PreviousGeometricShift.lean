module
prelude
public import MinimalGeometricShift

@[expose] public section
namespace Erdos41.PreviousGeometricShift
open MinimalGeometricShift

theorem positive (b d : Nat) (bp : 0<b) : 0<shift b d := by
  have ok := valid b d
  rcases Nat.eq_zero_or_pos (shift b d) with eq|done
  · rw [eq] at ok
    unfold safe at ok
    simp only [Nat.mul_zero,Nat.pow_zero,Nat.one_mul,Nat.zero_add] at ok
    have h : 0<b^(12*d) := Nat.pow_pos bp
    omega
  · exact done

/-- Lower geometric weight from the failed predecessor of the least
admissible shift. No search or evaluation of large exponents is needed. -/
theorem lower (b d : Nat) (bp : 0<b) :
    let A := b+1
    let s := shift b d
    b^12*A^(12*(s+d))≤A^12*b^(12*s)*(A^(12*d)+b^(12*d)) := by
  let A := b+1
  have pos := positive b d bp
  cases hs : shift b d with
  | zero => rw [hs] at pos; omega
  | succ z =>
    have prior := previous b d z (by rw [hs]; omega)
    change ¬ b^(12*z)*(A^(12*d)+b^(12*d))≤A^(12*(z+d)) at prior
    have strict : A^(12*(z+d))<b^(12*z)*(A^(12*d)+b^(12*d)) := Nat.lt_of_not_ge prior
    change b^12*A^(12*(z+1+d))≤A^12*b^(12*(z+1))*(A^(12*d)+b^(12*d))
    calc
      _ = (A^12*b^12)*A^(12*(z+d)) := by
        rw [show 12*(z+1+d)=12+12*(z+d) by omega,Nat.pow_add A 12 (12*(z+d))]
        grind
      _ ≤ (A^12*b^12)*(b^(12*z)*(A^(12*d)+b^(12*d))) :=
        Nat.mul_le_mul_left _ (Nat.le_of_lt strict)
      _ = _ := by
        rw [show 12*(z+1)=12+12*z by omega,Nat.pow_add b 12 (12*z)]
        grind

end Erdos41.PreviousGeometricShift
#print axioms Erdos41.PreviousGeometricShift.positive
#print axioms Erdos41.PreviousGeometricShift.lower
