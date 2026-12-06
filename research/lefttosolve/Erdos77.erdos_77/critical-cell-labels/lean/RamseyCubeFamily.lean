prelude
import RamseyCubeWalk
import RamseyCycleGap
import RamseySwitchKernel

namespace Erdos77CubeWalk

open Erdos77Binary (Cube add total total_one total_mono)
open Erdos77BinarySwitch (sum_add sum_scale)
open Erdos77CycleGap (bit cycle_occupancy)
open Erdos77SwitchRigidity (total_translate)

private theorem cube_constant (m : Nat) (c : Int) : total m (fun _ => c)=c*(2:Int)^m := by
  have h:=sum_scale m c (fun _ => 1)
  simpa only [Int.mul_one,total_one] using h

private theorem translated_sum (m h : Nat) (F : Cube m → Bool) :
    total m (fun x => Erdos77TripleEnergy.total h (fun i => bit (F (add m x (walk m i)))))=
      (h:Int)*total m (fun x => bit (F x)) := by
  induction h with
  | zero => rw [Int.natCast_zero,Int.zero_mul]; exact (cube_constant m 0).trans (Int.zero_mul _)
  | succ h ih =>
    change total m (fun x => Erdos77TripleEnergy.total h (fun i => bit (F (add m x (walk m i))))+
      bit (F (add m x (walk m h))))=_
    rw [sum_add,ih,total_translate m (walk m h) (fun x => bit (F x)),Int.natCast_succ,Int.add_mul,Int.one_mul]

/-- A family of m-bit words of pairwise Hamming distance at most m−t has
at most 2^(m−1)(m−t+1)/m members, in a denominator-free integer form. -/
theorem family_bound (m t : Nat) (hp : 0<t) (ht : t≤m+1) (F : Cube m → Bool)
    (diam : ∀x y, F x=true → F y=true → distance m x y+t≤m) :
    ((m+m:Nat):Int)*total m (fun x => bit (F x))≤((m:Int)+1-t)*(2:Int)^m := by
  let a (x : Cube m) (i : Nat):= F (add m x (walk m i))
  have per (x : Cube m) (i : Nat) : a x (i+m+m)=a x i := by
    simp only [a,walk_antipode,flip_flip]
  have sep (x : Cube m) (i j : Nat) (hij : i≤j) (fi : a x i=true) (fj : a x (j+m)=true) : t≤j-i := by
    have d:=diam _ _ fi fj
    change distance m (add m x (walk m i)) (add m x (walk m (j+m)))+t≤m at d
    rw [distance_add_left,walk_antipode] at d
    have e:=distance_flip_right m (walk m i) (walk m j)
    have l:=walk_distance m i j hij
    omega
  have row (x : Cube m) : Erdos77TripleEnergy.total (m+m) (fun i => bit (a x i))+(t:Int)≤(m:Int)+1 :=
    cycle_occupancy m t hp ht (a x) (per x) (sep x)
  have sum:=total_mono m row
  change total m (fun x => Erdos77TripleEnergy.total (m+m) (fun i => bit (F (add m x (walk m i))))+(t:Int))≤
    total m (fun _ => (m:Int)+1) at sum
  rw [sum_add,translated_sum,cube_constant,cube_constant] at sum
  rw [Int.sub_mul]
  omega

end Erdos77CubeWalk

#print axioms Erdos77CubeWalk.family_bound
