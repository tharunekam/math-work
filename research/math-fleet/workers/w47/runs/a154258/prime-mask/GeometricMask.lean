module

prelude
public import PeriodicMask
import Init.Data.Nat.Lemmas
import Init.Data.Int.Pow

@[expose] public section
namespace A154258.PrimeMask

theorem mask_mul_pred_add_one {q : Nat} (hq : 0 < q) (k : Nat) :
    mask q k * (2^q-1) + 1 = 2^(q*2^k) := by
  induction k with
  | zero =>
    simp only [mask,Nat.pow_zero,Nat.mul_one,Nat.one_mul]
    have h := Nat.two_pow_pos q
    omega
  | succ k ih =>
    let m := mask q k
    let w := q*2^k
    let R := 2^w
    let d := 2^q-1
    change m*d+1=R at ih
    have hbound : m < 2^w :=
      Nat.lt_pow_two_of_testBit m (fun _ i => testBit_mask_of_le hq i)
    have hwidth : q*2^(k+1) = w+w := by
      dsimp [w]; rw [Nat.pow_succ,Nat.mul_two,Nat.mul_add]
    rw [hwidth,Nat.pow_add]
    change (m ||| (m <<< w))*d+1=R*R
    rw [Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt hbound,Nat.shiftLeft_eq]
    change (m*R+m)*d+1=R*R
    rw [Nat.add_mul, Nat.mul_right_comm m R d]
    have h := congrArg (fun x => x*R) ih
    change (m*d+1)*R=R*R at h
    rw [Nat.add_mul,Nat.one_mul] at h
    omega

/-- A single finite geometric-series quotient computes the periodic bit mask. -/
theorem mask_eq_div {q : Nat} (hq : 0 < q) (k : Nat) :
    mask q k = (2^(q*2^k)-1)/(2^q-1) := by
  have h := mask_mul_pred_add_one hq k
  have hd := Nat.one_lt_two_pow (by omega : q ≠ 0)
  have he : 2^(q*2^k)-1 = mask q k*(2^q-1) := by omega
  rw [he,Nat.mul_div_cancel _ (by omega)]

end A154258.PrimeMask

#print axioms A154258.PrimeMask.mask_eq_div
