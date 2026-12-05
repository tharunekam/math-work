prelude
import RamseyPairCylinder

namespace Erdos77TwoPin

open Erdos77Binary (Cube total)
open Erdos77BinarySwitch (sum_add)
open Erdos77SwitchRigidity (sum_const)
open Erdos77ExtensionRows (Mask size)
open Erdos77Face (fixedCell)
open Erdos77CycleGap (bit)
open Erdos77CliqueIndependence (meetSize freeSize oriented_joint_count)

/-- Membership of a clique in the two distinguished vertices, which
receive opposite vertex colors. -/
inductive State where
  | free | top | bottom | blocked
  deriving DecidableEq

def stateOf : Bool → Bool → State
  | false,false => .free
  | true,false => .top
  | false,true => .bottom
  | true,true => .blocked

def used : State → Nat
  | .free => 0
  | .top | .bottom => 1
  | .blocked => 2

def accepts : State → Bool → Bool
  | .free,_ => true
  | .top,c => c
  | .bottom,c => !c
  | .blocked,_ => false

def hasTop : State → Bool | .top | .blocked => true | _ => false
def hasBottom : State → Bool | .bottom | .blocked => true | _ => false

def pinOverlap (p q : State) : Nat :=
  (if hasTop p && hasTop q then 1 else 0)+(if hasBottom p && hasBottom q then 1 else 0)

def slots (p q : State) (separate : Bool) : Int :=
  if separate then
    (bit (accepts p true)+bit (accepts p false))*(bit (accepts q true)+bit (accepts q false))
  else bit (accepts p true && accepts q true)+bit (accepts p false && accepts q false)

def visible : State → Bool
  | .blocked => false
  | _ => true

def crossPin : State → State → Bool
  | .top,.bottom | .bottom,.top => true
  | _,_ => false

def survives (p q : State) (inter : Nat) :=
  visible p && visible q && !(crossPin p q && decide (0<inter))

def pinHit (n : Nat) (e : Mask) (p : State) (x : Cube n) : Int :=
  bit (accepts p true)*bit (fixedCell n e true x)+bit (accepts p false)*bit (fixedCell n e false x)

private theorem bit_false : bit false=0 := rfl
private theorem bit_true : bit true=1 := rfl
private theorem sum_zero (n : Nat) : total n (fun _ => (0:Int))=0 := by simp [sum_const]

set_option maxHeartbeats 1000000 in
theorem joint_pin_slots (n : Nat) (e f : Mask) (p q : State) :
    total n (fun x => pinHit n e p x*pinHit n f q x)=
      slots p q (decide (meetSize n e f=0))*(2:Int)^(freeSize n e f) := by
  have form:=oriented_joint_count n e f
  cases p <;> cases q <;> by_cases z:meetSize n e f=0
  all_goals simp [pinHit,accepts,slots,bit_false,bit_true,Int.add_mul,Int.mul_add,sum_add,form,z,sum_zero] <;> omega

end Erdos77TwoPin

#print axioms Erdos77TwoPin.joint_pin_slots
