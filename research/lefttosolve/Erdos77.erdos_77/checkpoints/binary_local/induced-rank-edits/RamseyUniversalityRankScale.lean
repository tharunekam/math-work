prelude
import RamseyUniversalityRankEdits
import Init.Data.AC

namespace Erdos77Universality

private def cube (x : Nat) := x*x*x

private theorem dyadic_cube (a : Nat) (ha : 21≤a) : 128*cube (a+1)≤2^a := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ha
  clear ha
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    have grow : 128*cube (21+(n+1)+1) ≤ 2*(128*cube (21+n+1)) := by
      simp only [cube,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc]
      omega
    rw [show 21+(n+1)=(21+n)+1 by omega,Nat.pow_succ,Nat.mul_comm (2^(21+n)) 2]
    exact Nat.le_trans grow (Nat.mul_le_mul_left 2 ih)

/-- A growing threshold for ranks of ordinary 0/1 agreement matrices. -/
def rankScale (k : Nat) : Nat := k/(128*cube (k.log2+1))

theorem rankScale_pos (k : Nat) (large : 2^21≤k) : 0<rankScale k := by
  have kn : k≠0 := by omega
  have b : 21≤k.log2 := (Nat.le_log2 kn).mpr large
  have d := Nat.le_trans (dyadic_cube _ b) (Nat.log2_self_le kn)
  have positive : 0<128*cube (k.log2+1) := Nat.mul_pos (by decide)
    (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _))
  exact (Nat.le_div_iff_mul_le positive).mpr (by simpa only [Nat.one_mul] using d)

theorem rankScale_width (k : Nat) : 2*rankScale k≤k := by
  let b := k.log2+1
  have bp : 0<b := Nat.succ_pos _
  have cp : 0<cube b := Nat.mul_pos (Nat.mul_pos bp bp) bp
  have denom : 2≤128*cube b := by omega
  calc
    2*rankScale k = (k/(128*cube b))*2 := Nat.mul_comm _ _
    _ ≤ (k/(128*cube b))*(128*cube b) := Nat.mul_le_mul_left _ denom
    _ ≤ k := Nat.div_mul_le_self _ _

theorem rankScale_threshold (k N : Nat) (large : 2^21≤k) (order : 2^((k-2)/2)≤N) :
    let b := k.log2+1
    let t := rankScale k
    ((2*t * (2^b)^(2*t))^(b*2))^(8*b)≤N := by
  let b := k.log2+1
  let t := rankScale k
  have kn : k≠0 := by omega
  have b21 : 21≤k.log2 := (Nat.le_log2 kn).mpr large
  have base : 128*cube b≤k := Nat.le_trans (dyadic_cube _ b21) (Nat.log2_self_le kn)
  have used : 128*(t*cube b)≤k := by
    have h := Nat.div_mul_le_self k (128*cube b)
    change 128*((k/(128*cube b))*cube b)≤k
    exact (show 128*(k/(128*cube b)*cube b)=(k/(128*cube b))*(128*cube b) by ac_rfl) ▸ h
  have bp : 0<b := Nat.succ_pos _
  have positive : 0<cube b := Nat.mul_pos (Nat.mul_pos bp bp) bp
  have leused : t≤t*cube b := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left t positive
  have powbound : k<2^b := (Nat.log2_lt kn).mp (Nat.lt_succ_self _)
  have width : 2*t≤2^b := by omega
  have bits : ((b+b*(2*t))*(b*2))*(8*b)=16*cube b+32*(t*cube b) := by
    simp only [cube,Nat.add_mul]
    rw [show (16:Nat)=2*8 by decide,show (32:Nat)=2*(2*8) by decide]
    ac_rfl
  have budget : ((b+b*(2*t))*(b*2))*(8*b)≤(k-2)/2 := by
    rw [bits]
    omega
  have bound := Nat.pow_le_pow_left (growing_threshold (2*t) b width) (8*b)
  rw [← Nat.pow_mul 2 ((b+b*(2*t))*(b*2)) (8*b)] at bound
  exact Nat.le_trans bound (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) budget) order)

/-- Removing the finite agreement threshold gives an integer power bound
whose density exponent approaches two as the logarithmic parameter grows. -/
theorem eliminate_agreement_threshold (N B Q m : Nat) (positive : 0<N) (mp : 0<m)
    (order : B^m≤N) (edits : N^2≤B*Q) : N^(2*m-1)≤Q^m := by
  have powered := Nat.pow_le_pow_left edits m
  rw [← Nat.pow_mul,Nat.mul_pow] at powered
  have rhs := Nat.le_trans powered (Nat.mul_le_mul_right (Q^m) order)
  rw [show 2*m=(2*m-1)+1 by omega,Nat.pow_succ,Nat.mul_comm (N^(2*m-1))] at rhs
  exact Nat.le_of_mul_le_mul_left rhs positive

end Erdos77Universality

#print axioms Erdos77Universality.rankScale_width
#print axioms Erdos77Universality.rankScale_pos
#print axioms Erdos77Universality.rankScale_threshold

#print axioms Erdos77Universality.eliminate_agreement_threshold
