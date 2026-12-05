prelude
import RamseyOppositeClique
import RamseySlicedDensity

namespace Erdos77CliqueIndependence

open Erdos77Binary (Cube total)
open Erdos77BinarySwitch (sum_add sum_scale)
open Erdos77SwitchRigidity (sum_const)
open Erdos77ExtensionRows (Table Mask size Monochrome)
open Erdos77Face (fixedCell)
open Erdos77CycleGap (bit)

private theorem bit_false : bit false=0 := rfl
private theorem bit_true : bit true=1 := rfl
private theorem sum_zero (n : Nat) : total n (fun _ => (0:Int))=0 := by simp [sum_const]

set_option maxHeartbeats 1600000 in
theorem oriented_joint_count (n : Nat) (s t : Mask) (c d : Bool) :
    total n (fun x => bit (fixedCell n s c x)*bit (fixedCell n t d x))=
      if c=d ∨ meetSize n s t=0 then (2:Int)^(freeSize n s t) else 0 := by
  induction n with
  | zero => simp [total,fixedCell,bit_true,meetSize,freeSize]
  | succ n ih =>
    cases a:s n <;> cases b:t n <;> cases c <;> cases d <;> by_cases z:meetSize n s t=0
    all_goals simp [total,fixedCell,meetSize,freeSize,a,b,bit_false,sum_zero,ih,z,Int.pow_succ] <;> omega

end Erdos77CliqueIndependence

#print axioms Erdos77CliqueIndependence.oriented_joint_count
