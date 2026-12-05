prelude
import RamseyPinnedFamily

namespace Erdos77TwoPin

open Erdos77Binary (Cube total total_one total_mono)
open Erdos77BinarySwitch (sum_add sum_scale)
open Erdos77SwitchRigidity (sum_const)
open Erdos77ExtensionRows (Table Mask size Monochrome)
open Erdos77Face (fixedCell has_face fiber_population)
open Erdos77Harris (population)
open Erdos77CycleGap (bit)

private theorem pow_positive (n : Nat) : 0<(2:Int)^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

private theorem single_mass (n : Nat) (e : Mask) (p : State) :
    (2:Int)^(size n e+used p)*total n (pinHit n e p)=bit (visible p)*(2*(2:Int)^n) := by
  obtain ⟨d,⟨face⟩,len⟩:=has_face n e
  have vol (c : Bool) : total n (fun x => bit (fixedCell n e c x))=(2:Int)^d := by
    have h:=fiber_population c face (fun _ => true)
    have one : population d (fun _ => true)=(2:Int)^d := total_one d
    change population n (fun x => fixedCell n e c x)=(2:Int)^d
    simpa only [Bool.and_true,one] using h
  have coeff : (2:Int)^(used p)*(bit (accepts p true)+bit (accepts p false))=2*bit (visible p) := by
    cases p <;> decide
  have full : (2:Int)^(size n e)*2^d=2^n := by rw [←Int.pow_add,show size n e+d=n by omega]
  have count : total n (pinHit n e p)=(bit (accepts p true)+bit (accepts p false))*(2:Int)^d := by
    unfold pinHit; rw [sum_add,sum_scale,sum_scale,vol,vol,Int.add_mul]
  rw [count,Int.pow_add]
  calc
    _ = (2^(used p)*(bit (accepts p true)+bit (accepts p false)))*((2:Int)^(size n e)*2^d) := by
      simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    _ = _ := by rw [coeff,full]; simp only [Int.mul_assoc,Int.mul_left_comm]

theorem pinned_family_mass (n r : Nat) (F : List Mask) (rank : ∀e∈F,size (n+2) e=r) :
    (2:Int)^r*total n (pinnedFamily n F)=active n F*(2*(2:Int)^n) := by
  induction F with
  | nil => change (2:Int)^r*total n (fun _ => (0:Int))=0*(2*2^n); rw [sum_const]; simp
  | cons e es ih =>
    have head:=single_mass n e (boundary n e)
    rw [←boundary_size,rank e (List.Mem.head _)] at head
    have tail:=ih (fun z hz => rank z (List.mem_cons_of_mem _ hz))
    change (2:Int)^r*total n (fun x => pinHit n e (boundary n e) x+pinnedFamily n es x)=
      (bit (visible (boundary n e))+active n es)*(2*(2:Int)^n)
    rw [sum_add,Int.mul_add,head,tail,Int.add_mul]

private theorem cover_sum (n : Nat) (X Y : Cube n → Int) (cx : ∀x,1≤X x) (cy : ∀x,1≤Y x) :
    0≤total n (fun x => X x*Y x)-total n X-total n Y+(2:Int)^n := by
  have eq (x : Cube n) : (X x-1)*(Y x-1)+X x+Y x=X x*Y x+1 := by
    rw [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one]; omega
  have sums:=congrArg (total n) (funext eq)
  simp only [sum_add,total_one] at sums
  have pos:=total_mono n (fun x => Int.mul_nonneg (show 0≤X x-1 by have h:=cx x; omega)
    (show 0≤Y x-1 by have h:=cy x; omega))
  rw [sum_const,Int.mul_zero] at pos
  omega

private theorem surplus_algebra (R S D X Y J f h M : Int)
    (positive : 0<D) (scale : 0≤R*S) (x : R*X=D*f) (y : S*Y=D*h)
    (joint : (R*S)*J=D*(f*h-M)) (cover : 0≤J-X-Y+D) : M≤(f-R)*(h-S) := by
  have basic:=Int.mul_nonneg scale cover
  have vx : (R*S)*X=S*(R*X) := by rw [Int.mul_assoc,Int.mul_left_comm]
  have vy : (R*S)*Y=R*(S*Y) := Int.mul_assoc _ _ _
  rw [Int.mul_add,Int.mul_sub,Int.mul_sub,joint,vx,vy,x,y] at basic
  have identity : D*((f-R)*(h-S)-M)=D*(f*h-M)-S*(D*f)-R*(D*h)+(R*S)*D := by
    simp only [Int.mul_sub,Int.mul_comm,Int.mul_left_comm]
    omega
  rw [←identity] at basic
  apply Int.le_of_not_gt
  intro bad
  have neg:=Int.mul_neg_of_pos_of_neg positive (show (f-R)*(h-S)-M<0 by omega)
  omega

/-- If every extension of the two opposite vertex pins has at least
one witness from each clique family, the residual numbers of active
cliques have product at least the full incompatible-pair count. -/
theorem actual_two_pin_surplus (n k l : Nat) (G : Table) (F H : List Mask)
    (red : ∀e∈F,size (n+2) e=k+1 ∧ Monochrome (n+2) G true e)
    (blue : ∀f∈H,size (n+2) f=l+1 ∧ Monochrome (n+2) G false f)
    (cx : ∀x,1≤pinnedFamily n F x) (cy : ∀x,1≤pinnedFamily n H x) :
    conflicts n F H≤(active n F-(2:Int)^k)*(active n H-(2:Int)^l) := by
  let R:=(2:Int)^k
  let S:=(2:Int)^l
  let D:=(2:Int)^n
  let X:=total n (pinnedFamily n F)
  let Y:=total n (pinnedFamily n H)
  let J:=total n (fun x => pinnedFamily n F x*pinnedFamily n H x)
  let f:=active n F
  let h:=active n H
  let M:=conflicts n F H
  have left:=pinned_family_mass n (k+1) F (fun e he => (red e he).1)
  have right:=pinned_family_mass n (l+1) H (fun e he => (blue e he).1)
  have pair:=actual_two_pin_family n (k+1) (l+1) G F H red blue
  have left₂ : (R*2)*X=f*(2*D) := by simpa only [Int.pow_succ] using left
  have right₂ : (S*2)*Y=h*(2*D) := by simpa only [Int.pow_succ] using right
  have pair₄ : ((R*2)*(S*2))*J=(f*h-M)*(4*D) := by simpa only [Int.pow_add,Int.pow_succ,Int.pow_one] using pair
  have normalize (a b c d : Int) (eq : (a*2)*b=c*(2*d)) : a*b=d*c := by
    have lhs : (a*2)*b=2*(a*b) := by simp only [Int.mul_assoc,Int.mul_left_comm]
    have rhs : c*(2*d)=2*(d*c) := by simp only [Int.mul_assoc,Int.mul_comm]
    rw [lhs,rhs] at eq; omega
  have jl : ((R*2)*(S*2))*J=4*((R*S)*J) := by
    rw [show (4:Int)=2*2 by decide]; simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have jr : (f*h-M)*(4*D)=4*(D*(f*h-M)) := by simp only [Int.mul_assoc,Int.mul_comm]
  rw [jl,jr] at pair₄
  exact surplus_algebra R S D X Y J f h M (pow_positive n)
    (Int.mul_nonneg (Int.le_of_lt (pow_positive k)) (Int.le_of_lt (pow_positive l)))
    (normalize _ _ _ _ left₂) (normalize _ _ _ _ right₂) (by omega) (cover_sum n _ _ cx cy)

end Erdos77TwoPin

#print axioms Erdos77TwoPin.pinned_family_mass
#print axioms Erdos77TwoPin.actual_two_pin_surplus
