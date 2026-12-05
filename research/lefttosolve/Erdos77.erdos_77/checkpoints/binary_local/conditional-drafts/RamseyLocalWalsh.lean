prelude
import BinaryFibers
import RamseyOppositeClique
import RamseySwitchRigidity

namespace Erdos77LocalWalsh

open Erdos77Binary (Cube total origin)
open Erdos77BinarySwitch (sum_add sum_scale)
open Erdos77SwitchRigidity (sum_const)
open Erdos77ExtensionRows (Mask)
open Erdos77CliqueIndependence (meetSize)

/-- Unnormalized Walsh coefficient, with the positive sign on the
one-side of a selected vertex coordinate. -/
def walsh : (n : Nat) → (Cube n → Int) → Cube n → Int
  | 0,f,_ => f ()
  | n+1,f,(b,w) =>
    if b then walsh n (fun x => f (true,x)) w-walsh n (fun x => f (false,x)) w
    else walsh n (fun x => f (false,x)) w+walsh n (fun x => f (true,x)) w

theorem walsh_origin (n : Nat) (f : Cube n → Int) : walsh n f (origin n)=total n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [origin,walsh,Bool.false_eq_true,if_false,total,ih]

theorem walsh_add (n : Nat) (f g : Cube n → Int) (w : Cube n) :
    walsh n (fun x => f x+g x) w=walsh n f w+walsh n g w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases w with ⟨b,w⟩
    cases b <;> simp only [walsh,Bool.false_eq_true,if_false,if_true,ih] <;> omega

theorem walsh_zero (n : Nat) (w : Cube n) : walsh n (fun _ => 0) w=0 := by
  have h:=walsh_add n (fun _ => 0) (fun _ => 0) w
  simp only [Int.add_zero] at h
  omega

private theorem twice_product (a b c d : Int) : (a+b)*(c+d)+(b-a)*(d-c)=2*(a*c+b*d) := by
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub]
  omega

/-- Finite Parseval identity for two arbitrary integer functions on
the binary cube. -/
theorem walsh_parseval (n : Nat) (f g : Cube n → Int) :
    total n (fun w => walsh n f w*walsh n g w)=(2:Int)^n*total n (fun x => f x*g x) := by
  induction n with
  | zero => simp [total,walsh]
  | succ n ih =>
    let f₀ (x : Cube n) := f (false,x)
    let f₁ (x : Cube n) := f (true,x)
    let g₀ (x : Cube n) := g (false,x)
    let g₁ (x : Cube n) := g (true,x)
    let a (w : Cube n) := walsh n f₀ w
    let b (w : Cube n) := walsh n f₁ w
    let c (w : Cube n) := walsh n g₀ w
    let d (w : Cube n) := walsh n g₁ w
    change total n (fun w => (a w+b w)*(c w+d w))+total n (fun w => (b w-a w)*(d w-c w))=_
    rw [←sum_add]
    have eq:(fun w => (a w+b w)*(c w+d w)+(b w-a w)*(d w-c w))=(fun w => 2*(a w*c w+b w*d w)) :=
      funext (fun w => twice_product _ _ _ _)
    rw [eq,sum_scale,sum_add]
    change 2*(total n (fun w => walsh n f₀ w*walsh n g₀ w)+total n (fun w => walsh n f₁ w*walsh n g₁ w))=
      (2:Int)^(n+1)*(total n (fun x => f₀ x*g₀ x)+total n (fun x => f₁ x*g₁ x))
    rw [ih,ih,←Int.mul_add,Int.pow_succ,Int.mul_comm _ 2,Int.mul_assoc]

/-- A score is local to s when changing any coordinate outside s
leaves it unchanged. The recursion records this property on each
half cube, including after conditioning on the last coordinate. -/
def Local : (n : Nat) → Mask → (Cube n → Int) → Prop
  | 0,_,_ => True
  | n+1,s,f => Local n s (fun x => f (false,x)) ∧ Local n s (fun x => f (true,x)) ∧
    (s n=false → (fun x : Cube n => f (false,x))=(fun x : Cube n => f (true,x)))

def Supported : (n : Nat) → Cube n → Mask → Prop
  | 0,_,_ => True
  | n+1,(b,w),s => Supported n w s ∧ (b=true → s n=true)

def order : (n : Nat) → Cube n → Nat
  | 0,_ => 0
  | n+1,(b,w) => order n w+(if b then 1 else 0)

theorem local_walsh_zero (n : Nat) (s : Mask) (f : Cube n → Int) (w : Cube n)
    (loc : Local n s f) (absent : ¬Supported n w s) : walsh n f w=0 := by
  induction n with
  | zero => exact (absent trivial).elim
  | succ n ih =>
    rcases w with ⟨b,w⟩
    by_cases tail : Supported n w s
    · have on : b=true := by cases b <;> simp_all [Supported]
      have off : s n=false := by cases e:s n <;> simp_all [Supported]
      have equal:=loc.2.2 off
      simp [walsh,on,equal]
    · have lo:=ih (fun x => f (false,x)) w loc.1 tail
      have hi:=ih (fun x => f (true,x)) w loc.2.1 tail
      cases b <;> simp [walsh,lo,hi]

theorem order_le_overlap (n : Nat) (w : Cube n) (s t : Mask)
    (hs : Supported n w s) (ht : Supported n w t) : order n w≤meetSize n s t := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rcases w with ⟨b,w⟩
    have tail:=ih w hs.1 ht.1
    cases b
    · simp only [order,Bool.false_eq_true,if_false,Nat.add_zero,meetSize]; omega
    · have l:=hs.2 rfl
      have r:=ht.2 rfl
      simp [order,meetSize,l,r]; omega

end Erdos77LocalWalsh

#print axioms Erdos77LocalWalsh.walsh_add
#print axioms Erdos77LocalWalsh.walsh_parseval
#print axioms Erdos77LocalWalsh.local_walsh_zero
#print axioms Erdos77LocalWalsh.order_le_overlap
