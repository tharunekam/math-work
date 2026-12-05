prelude
import RamseyChildCovariance

namespace Erdos77LocalWalsh

open Erdos77Binary (Cube total total_one total_mono)
open Erdos77BinarySwitch (sum_add)
open Erdos77SwitchRigidity (sum_const)
open Erdos77ExtensionRows (Table Mask)

private theorem pow_positive (n : Nat) : 0<(2:Int)^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

private theorem surplus_identity (n : Nat) (X Y : Cube n → Int) (dot : Int)
    (cov : (2:Int)^n*total n (fun x => X x*Y x)=total n X*total n Y+dot) :
    (total n X-(2:Int)^n)*(total n Y-(2:Int)^n)+dot=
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
  dsimp only [D,J]
  rw [Int.mul_comm (total n X) ((2:Int)^n),cov]
  omega

/-- A certificate evaluating the centered product of the two counts on
a restricted cube using only its one-coordinate child sums. -/
def certificate (n : Nat) (pin : Mask) (X Y : Cube n → Int) : Int :=
  (total n X-(2:Int)^n)*(total n Y-(2:Int)^n)+
    overVertices n (fun i => if pin i then 0 else childDifference n X i*childDifference n Y i)

theorem certificate_nonnegative (n : Nat) (G : Table) (F H : List (Term n))
    (red : InColor n G true F) (blue : InColor n G false H) (pin value : Mask)
    (hitF : ∀x,1≤sumScores n F (recode n (pinRule pin value) x))
    (hitH : ∀x,1≤sumScores n H (recode n (pinRule pin value) x)) :
    0≤certificate n pin (fun x => sumScores n F (recode n (pinRule pin value) x))
      (fun x => sumScores n H (recode n (pinRule pin value) x)) := by
  let X:=fun x => sumScores n F (recode n (pinRule pin value) x)
  let Y:=fun x => sumScores n H (recode n (pinRule pin value) x)
  have cov:=exact_child_covariance n G F H red blue pin value
  have eq:=surplus_identity n X Y _ cov
  have each (x : Cube n) : 0≤(X x-1)*(Y x-1) := Int.mul_nonneg
    (show 0≤X x-1 by have h:1≤X x:=hitF x; omega) (show 0≤Y x-1 by have h:1≤Y x:=hitH x; omega)
  have pos:=total_mono n each
  rw [sum_const,Int.mul_zero] at pos
  change 0≤certificate n pin X Y
  unfold certificate
  rw [eq]
  exact Int.mul_nonneg (Int.le_of_lt (pow_positive n)) pos

/-- A negative local certificate gives an actual completed vertex
coloring that lacks at least one of the two required clique hits. -/
theorem negative_certificate_witness (n : Nat) (G : Table) (F H : List (Term n))
    (red : InColor n G true F) (blue : InColor n G false H) (pin value : Mask)
    (neg : certificate n pin (fun x => sumScores n F (recode n (pinRule pin value) x))
      (fun x => sumScores n H (recode n (pinRule pin value) x))<0) :
    ∃x : Cube n,sumScores n F (recode n (pinRule pin value) x)<1 ∨
      sumScores n H (recode n (pinRule pin value) x)<1 := by
  apply Classical.byContradiction
  intro none
  have f (x : Cube n) : 1≤sumScores n F (recode n (pinRule pin value) x) :=
    Int.le_of_not_gt (fun h => none ⟨x,Or.inl h⟩)
  have h (x : Cube n) : 1≤sumScores n H (recode n (pinRule pin value) x) :=
    Int.le_of_not_gt (fun z => none ⟨x,Or.inr z⟩)
  exact Int.not_lt_of_ge (certificate_nonnegative n G F H red blue pin value f h) neg

end Erdos77LocalWalsh

#print axioms Erdos77LocalWalsh.certificate_nonnegative
#print axioms Erdos77LocalWalsh.negative_certificate_witness
