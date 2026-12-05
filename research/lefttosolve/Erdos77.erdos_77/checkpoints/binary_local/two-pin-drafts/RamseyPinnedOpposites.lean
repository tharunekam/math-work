prelude
import RamseyPinnedCliques

namespace Erdos77TwoPin

open Erdos77Binary (Cube total)
open Erdos77ExtensionRows (Table Mask size Monochrome)
open Erdos77CliqueIndependence (meetSize freeSize sizes opposite_intersection)

private theorem coefficient (p q : State) (m : Nat) (compat : m+pinOverlap p q≤1) :
    (2:Int)^(used p+used q)*slots p q (decide (m=0))*2^m=if survives p q m then 4 else 0 := by
  have small : m=0 ∨ m=1 := by omega
  rcases small with zero|one
  · subst m; cases p <;> cases q <;> decide
  · subst m; cases p <;> cases q <;>
      first | decide | exact False.elim ((by decide : ¬_) compat)

private theorem rescale (a u free n m : Nat) (w : Int) (dims : a+free=n+m) :
    (2:Int)^(a+u)*(w*2^free)=(2^u*w*2^m)*2^n := by
  rw [Int.mul_left_comm _ w,←Int.pow_add,show a+u+free=n+m+u by omega,Int.pow_add,Int.pow_add]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem joint_pin_scaled (n : Nat) (e f : Mask) (p q : State)
    (compat : meetSize n e f+pinOverlap p q≤1) :
    (2:Int)^(size n e+size n f+(used p+used q))*total n (fun x => pinHit n e p x*pinHit n f q x)=
      (if survives p q (meetSize n e f) then 4 else 0)*(2:Int)^n := by
  rw [joint_pin_slots,rescale _ _ _ n _ _ (sizes n e f),coefficient p q _ compat]

def boundary (n : Nat) (s : Mask) := stateOf (s n) (s (n+1))

theorem boundary_size (n : Nat) (s : Mask) : size (n+2) s=size n s+used (boundary n s) := by
  cases a:s n <;> cases b:s (n+1) <;> simp [size,boundary,stateOf,used,a,b] <;> omega

theorem boundary_meet (n : Nat) (s t : Mask) :
    meetSize (n+2) s t=meetSize n s t+pinOverlap (boundary n s) (boundary n t) := by
  cases a:s n <;> cases b:s (n+1) <;> cases c:t n <;> cases d:t (n+1) <;>
    simp [meetSize,boundary,stateOf,pinOverlap,hasTop,hasBottom,a,b,c,d] <;> omega

/-- For opposite graph-edge colors, after pinning the last two vertex
colors to opposite values each pair of clique witnesses either has
its independent product probability or is incompatible. The
incompatible pairs are exactly those with blocked or conflicting pins. -/
theorem actual_two_pin_count (n : Nat) (G : Table) (s t : Mask)
    (red : Monochrome (n+2) G true s) (blue : Monochrome (n+2) G false t) :
    (2:Int)^(size (n+2) s+size (n+2) t)*
      total n (fun x => pinHit n s (boundary n s) x*pinHit n t (boundary n t) x)=
      (if survives (boundary n s) (boundary n t) (meetSize n s t) then 4 else 0)*(2:Int)^n := by
  have comp:=opposite_intersection (n+2) G s t red blue
  rw [boundary_meet] at comp
  rw [boundary_size,boundary_size]
  rw [show size n s+used (boundary n s)+(size n t+used (boundary n t))=
    size n s+size n t+(used (boundary n s)+used (boundary n t)) by omega]
  exact joint_pin_scaled n s t _ _ comp

end Erdos77TwoPin

#print axioms Erdos77TwoPin.joint_pin_scaled
#print axioms Erdos77TwoPin.boundary_size
#print axioms Erdos77TwoPin.boundary_meet
#print axioms Erdos77TwoPin.actual_two_pin_count
