prelude
import RamseyCliqueFamily

namespace Erdos77CliqueIndependence

open Erdos77Binary (Cube total total_one)
open Erdos77BinarySwitch (sum_add)
open Erdos77ExtensionRows (Mask Table size Monochrome)
open Erdos77PropertyB (constantWord hits hits_constant)
open Erdos77CycleGap (bit)
open Erdos77Anchor (sum_at_le)

private theorem power_positive (n : Nat) : 0<(2:Int)^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

private theorem covariance_algebra (K L D TX TY J f h : Int) (Kpos : 0<K) (Lpos : 0<L)
    (X : K*TX=2*(f*D)) (Y : L*TY=2*(h*D)) (both : (K*L)*J=f*(h*(4*D))) :
    D*J=TX*TY := by
  apply Int.eq_of_mul_eq_mul_left (a:=K*L) (Int.ne_of_gt (Int.mul_pos Kpos Lpos))
  calc
    (K*L)*(D*J) = D*((K*L)*J) := by rw [Int.mul_left_comm]
    _ = D*(f*(h*(4*D))) := by rw [both]
    _ = (2*(f*D))*(2*(h*D)) := by
      rw [show (4:Int)=2*2 by decide]
      simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    _ = (K*TX)*(L*TY) := by rw [X,Y]
    _ = (K*L)*(TX*TY) := by simp only [Int.mul_assoc,Int.mul_left_comm]

/-- The counts of vertex-monochromatic cliques in *opposite edge
colors* have exactly zero covariance under a fair vertex coloring. -/
theorem fair_covariance_zero (n r s : Nat) (G : Table) (F H : List Mask) (rn : r≤n) (sn : s≤n)
    (red : ∀e∈F,size n e=r ∧ Monochrome n G true e)
    (blue : ∀f∈H,size n f=s ∧ Monochrome n G false f) :
    (2:Int)^n*total n (fun x => monoFamily n F x*monoFamily n H x)=
      total n (monoFamily n F)*total n (monoFamily n H) := by
  have both:=fair_family_count n r s G F H red blue
  rw [Int.pow_add] at both
  exact covariance_algebra _ _ _ _ _ _ _ _ (power_positive r) (power_positive s)
    (monoFamily_total n r F (fun e he => (red e he).1) rn)
    (monoFamily_total n s H (fun e he => (blue e he).1) sn) both

private theorem gaps (n : Nat) (X Y : Cube n → Int)
    (uncorrelated : (2:Int)^n*total n (fun x => X x*Y x)=total n X*total n Y) :
    (total n X-(2:Int)^n)*(total n Y-(2:Int)^n)=
      (2:Int)^n*total n (fun x => (X x-1)*(Y x-1)) := by
  have point (x : Cube n) : (X x-1)*(Y x-1)+X x+Y x=X x*Y x+1 := by
    rw [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one]; omega
  have sums:=congrArg (total n) (funext point)
  simp only [sum_add,total_one] at sums
  let D:=(2:Int)^n
  let J:=total n (fun x => X x*Y x)
  have gap : total n (fun x => (X x-1)*(Y x-1))=J-total n X-total n Y+D := by
    unfold J D; omega
  rw [gap,Int.sub_mul,Int.mul_sub,Int.mul_sub,Int.mul_add,Int.mul_sub,Int.mul_sub]
  change _=D*J-D*total n X-D*total n Y+D*D
  rw [show D*J=total n X*total n Y from uncorrelated,Int.mul_comm (total n X) D]
  dsimp only [D]
  omega

private theorem monoFamily_at_constant (n : Nat) (F : List Mask) (c : Bool) :
    (F.length:Int)≤monoFamily n F (constantWord n c) := by
  have nonneg (d : Bool) (x : Cube n) : 0≤hits n d F x := by
    induction F with
    | nil => exact Int.le_refl _
    | cons e es ih => simp only [hits]; cases Erdos77Face.fixedCell n e d x <;> simp only [bit] <;> omega
  rw [monoFamily_hits]
  cases c
  · rw [hits_constant]; have h:=nonneg true (constantWord n false); omega
  · rw [hits_constant]; have h:=nonneg false (constantWord n true); omega

/-- If both clique families cover all binary vertex colorings, their
positive surpluses over one witness obey a product inequality. The
two constant vertex colorings contribute the indicated exact term. -/
theorem joint_propertyB_surplus (n r s : Nat) (G : Table) (F H : List Mask)
    (rn : r≤n+1) (sn : s≤n+1)
    (red : ∀e∈F,size (n+1) e=r ∧ Monochrome (n+1) G true e)
    (blue : ∀f∈H,size (n+1) f=s ∧ Monochrome (n+1) G false f)
    (coverF : ∀x,1≤monoFamily (n+1) F x) (coverH : ∀x,1≤monoFamily (n+1) H x)
    :
    (2:Int)^(n+1)*(2*(((F.length:Int)-1)*((H.length:Int)-1))) ≤
    (total (n+1) (monoFamily (n+1) F)-(2:Int)^(n+1))*
      (total (n+1) (monoFamily (n+1) H)-(2:Int)^(n+1)) := by
  have nonemptyH : 0<H.length := by
    cases H with
    | nil => have bad:=coverH (constantWord (n+1) false); change 1≤(0:Int) at bad; omega
    | cons h t => simp
  let N:=n+1
  let X:=monoFamily N F
  let Y:=monoFamily N H
  let slack (x : Cube N):=(X x-1)*(Y x-1)
  have nonneg (x : Cube N) : 0≤slack x := Int.mul_nonneg (show 0≤X x-1 by have h:1≤X x:=coverF x; omega)
    (show 0≤Y x-1 by have h:1≤Y x:=coverH x; omega)
  have mono (c : Bool) : ((F.length:Int)-1)*((H.length:Int)-1)≤slack (constantWord N c) := by
    have A:=monoFamily_at_constant N F c
    have B:=monoFamily_at_constant N H c
    have Xge : (F.length:Int)-1≤X (constantWord N c)-1 := by exact Int.sub_le_sub_right A 1
    have Yge : (H.length:Int)-1≤Y (constantWord N c)-1 := by exact Int.sub_le_sub_right B 1
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right Xge (by omega))
      (Int.mul_le_mul_of_nonneg_left Yge (by have h:1≤X (constantWord N c):=coverF _; omega))
  have L:=sum_at_le n (fun y => slack (false,y)) (fun y => nonneg _) (constantWord n false)
  have R:=sum_at_le n (fun y => slack (true,y)) (fun y => nonneg _) (constantWord n true)
  have endpoints : slack (constantWord N false)+slack (constantWord N true)≤total N slack := Int.add_le_add L R
  have both:=Int.add_le_add (mono false) (mono true)
  have lower : 2*(((F.length:Int)-1)*((H.length:Int)-1))≤total N slack := by omega
  have cov:=fair_covariance_zero N r s G F H rn sn red blue
  have eq:=gaps N X Y cov
  rw [eq]
  exact Int.mul_le_mul_of_nonneg_left lower (Int.le_of_lt (power_positive N))

end Erdos77CliqueIndependence

#print axioms Erdos77CliqueIndependence.fair_covariance_zero
#print axioms Erdos77CliqueIndependence.joint_propertyB_surplus
