import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace Erdos77RowBalls

open Finset

/-- Integral entropy estimate for the first d binomial coefficients of
a q-coordinate trace family. The weights are powers of sixteen. -/
theorem binomial_trace_entropy {q d : ℕ} (dq : d≤q) :
    (∑i∈Finset.Iic d,q.choose i)^8≤2^(32*d+q) := by
  let F:=∑i∈Finset.Iic d,q.choose i
  have weight : 16^(q-d)*F≤17^q := calc
    _ = ∑i∈Finset.Iic d,16^(q-d)*q.choose i := Finset.mul_sum _ _ _
    _ ≤ ∑i∈Finset.Iic d,16^(q-i)*q.choose i :=
      Finset.sum_le_sum (fun i hi => Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide : 0<16) (Nat.sub_le_sub_left (Finset.mem_Iic.mp hi) q)))
    _ ≤ ∑i∈Finset.range (q+1),16^(q-i)*q.choose i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact Finset.mem_range.mpr ((Finset.mem_Iic.mp hi).trans_lt (Nat.lt_succ_of_le dq))
      · exact fun _ _ _ => Nat.zero_le _
    _ = 17^q := by
      simpa only [Nat.cast_id,one_pow,one_mul,show (1:ℕ)+16=17 by decide] using
        (add_pow (1:ℕ) 16 q).symm
  have base : (17:ℕ)^8≤2*16^8 := by decide
  have upper : (17^q)^8≤((2:ℕ)*16^8)^q := calc
    _ = (17^8)^q := ((pow_mul 17 q 8).symm.trans
      (congrArg (fun j : ℕ => (17:ℕ)^j) (Nat.mul_comm q 8))).trans (pow_mul 17 8 q)
    _ ≤ _ := Nat.pow_le_pow_left base q
  have denom : ((16:ℕ)^(q-d))^8=2^(32*(q-d)) := calc
    _ = 16^((q-d)*8) := (pow_mul _ _ _).symm
    _ = (2^4)^((q-d)*8) := rfl
    _ = 2^(4*((q-d)*8)) := (pow_mul _ _ _).symm
    _ = _ := congrArg (fun j : ℕ => (2:ℕ)^j) (by omega)
  have align : ((2:ℕ)*16^8)^q=(16^(q-d))^8*2^(32*d+q) := calc
    _ = 2^q*(16^8)^q := mul_pow _ _ _
    _ = 2^q*(2^32)^q := by rw [show (16:ℕ)^8=2^32 by decide]
    _ = 2^(q+32*q) := (congrArg (fun v : ℕ => 2^q*v) (pow_mul 2 32 q).symm).trans
      (pow_add 2 q (32*q)).symm
    _ = 2^(32*(q-d)+(32*d+q)) := congrArg (fun j : ℕ => (2:ℕ)^j) (by omega)
    _ = _ := by rw [pow_add 2 (32*(q-d)) (32*d+q),denom]
  have lower:=(Nat.pow_le_pow_left weight 8).trans (upper.trans_eq align)
  rw [mul_pow] at lower
  exact Nat.le_of_mul_le_mul_left lower (Nat.pow_pos (Nat.pow_pos (by decide)))

/-- At conference order N=4B+1, a length-3m sample has room to distinguish
all N rows at exterior distance 2B whenever N≤2^m and m>0. -/
theorem conference_sample_room {B m : ℕ} (bp : 0<B) (mp : 0<m) (cap : 4*B+1≤2^m) :
    (4*B+1)^2*(2*B+1)^(3*m)<(4*B+1)^(3*m) := by
  have rate : 4*(2*B+1)^3<(4*B+1)^3 := by
    obtain ⟨b,rfl⟩:=Nat.exists_eq_succ_of_ne_zero bp.ne'
    nlinarith only [Nat.zero_le (b^3),Nat.zero_le (b^2),Nat.zero_le b]
  have size : (4*B+1)^2≤4^m := calc
    _ ≤ (2^m)^2 := Nat.pow_le_pow_left cap 2
    _ = (2^2)^m := ((pow_mul 2 m 2).symm.trans
      (congrArg (fun j : ℕ => (2:ℕ)^j) (Nat.mul_comm m 2))).trans (pow_mul 2 2 m)
    _ = _ := rfl
  calc
    _ ≤ 4^m*(2*B+1)^(3*m) := Nat.mul_le_mul_right _ size
    _ = (4*(2*B+1)^3)^m := by rw [mul_pow,pow_mul]
    _ < ((4*B+1)^3)^m := Nat.pow_lt_pow_left rate mp.ne'
    _ = _ := (pow_mul _ _ _).symm

/-- A sample of size 3m separating more than 2^(m-1) vertices cannot
have VC dimension as small as floor(m/8) for m≥8. -/
theorem trace_dimension_eighth {N m d : ℕ} (large : 8≤m) (lower : 2^(m-1)<N)
    (trace : N≤∑i∈Finset.Iic d,(3*m).choose i) : m/8<d := by
  by_contra! small
  have entropy:=binomial_trace_entropy (q:=3*m) (d:=d) (by omega)
  have low : (2^(m-1))^8<N^8 := Nat.pow_lt_pow_left lower (by decide)
  have upper := (Nat.pow_le_pow_left trace 8).trans entropy
  rw [←pow_mul] at low
  have ex : 32*d+3*m≤(m-1)*8 := by omega
  exact (Nat.not_lt_of_ge (upper.trans (Nat.pow_le_pow_right (by decide) ex))) low

end Erdos77RowBalls

#print axioms Erdos77RowBalls.binomial_trace_entropy
#print axioms Erdos77RowBalls.conference_sample_room
#print axioms Erdos77RowBalls.trace_dimension_eighth
