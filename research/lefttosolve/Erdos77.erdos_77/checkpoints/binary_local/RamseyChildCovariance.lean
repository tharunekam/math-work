prelude
import RamseyConditionalCovariance

namespace Erdos77LocalWalsh

open Erdos77Binary (Cube total total_one total_mono origin)
open Erdos77BinarySwitch (sum_add)
open Erdos77SwitchRigidity (sum_const)
open Erdos77ExtensionRows (Table Mask)

/-- Difference of the two unnormalized child sums obtained by fixing
a single vertex coordinate to one or zero. -/
def childDifference : (n : Nat) → (Cube n → Int) → Nat → Int
  | 0,_,_ => 0
  | n+1,f,i => if i=n then total n (fun x => f (true,x))-total n (fun x => f (false,x))
    else childDifference n (fun x => f (false,x)) i+childDifference n (fun x => f (true,x)) i

def basis : (n : Nat) → Nat → Cube n
  | 0,_ => ()
  | n+1,i => if i=n then (true,origin n) else (false,basis n i)

def overVertices : Nat → (Nat → Int) → Int
  | 0,_ => 0
  | n+1,f => overVertices n f+f n

private theorem sum_congr (n : Nat) (a b : Nat → Int) (eq : ∀i,i<n → a i=b i) :
    overVertices n a=overVertices n b := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [overVertices,ih (fun i hi => eq i (by omega)),eq n (by omega)]

theorem basis_difference (n : Nat) (f : Cube n → Int) (i : Nat) (hi : i<n) :
    walsh n f (basis n i)=childDifference n f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases top:i=n
    · simp [basis,childDifference,walsh,top,walsh_origin]
    · have old:i<n := by omega
      simp [basis,childDifference,walsh,top,ih _ old]

private theorem first_order_sum (n : Nat) (f : Cube n → Int) :
    firstOrder n f=overVertices n (fun i => f (basis n i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a:=ih (fun w => f (false,w))
    have changeOld:=sum_congr n (fun i => f (false,basis n i)) (fun i => f (basis (n+1) i))
      (fun i hi => by simp [basis,Nat.ne_of_lt hi])
    change f (true,origin n)+firstOrder n (fun w => f (false,w))=
      overVertices n (fun i => f (basis (n+1) i))+f (basis (n+1) n)
    rw [a,changeOld]
    simp [basis,Int.add_comm]

theorem pinned_difference_zero (n : Nat) (f : Cube n → Int) (pin value : Mask) (i : Nat) (hi : i<n)
    (fixed : pin i=true) : childDifference n (fun x => f (recode n (pinRule pin value) x)) i=0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq:i=n
    · subst i; simp [childDifference,recode,pinRule,fixed]
    · have old:i<n:=by omega
      simp only [childDifference,if_neg eq,recode]
      rw [ih (fun x => f (pinRule pin value n false,x)) old,ih (fun x => f (pinRule pin value n true,x)) old]
      rfl

/-- Literal child sums at every free vertex give the entire
conditional covariance; pinned coordinates are explicitly excluded. -/
theorem exact_child_covariance (n : Nat) (G : Table) (F H : List (Term n))
    (red : InColor n G true F) (blue : InColor n G false H) (pin value : Mask) :
    let Z:=recode n (pinRule pin value)
    let X:=fun x => sumScores n F (Z x)
    let Y:=fun x => sumScores n H (Z x)
    (2:Int)^n*total n (fun x => X x*Y x)=total n X*total n Y+
      overVertices n (fun i => if pin i then 0 else childDifference n X i*childDifference n Y i) := by
  let Z:=recode n (pinRule pin value)
  let X:=fun x => sumScores n F (Z x)
  let Y:=fun x => sumScores n H (Z x)
  have h:=every_partial_covariance n G F H red blue pin value
  change _=_+firstOrder n (fun w => walsh n X w*walsh n Y w) at h
  rw [first_order_sum] at h
  have same:=sum_congr n (fun i => walsh n X (basis n i)*walsh n Y (basis n i))
    (fun i => if pin i then 0 else childDifference n X i*childDifference n Y i) (by
      intro i hi
      rw [basis_difference n X i hi,basis_difference n Y i hi]
      cases e:pin i
      · rfl
      · have z:=pinned_difference_zero n (sumScores n F) pin value i hi e
        change childDifference n X i=0 at z
        rw [z,Int.zero_mul]
        rfl)
  rw [same] at h
  exact h

end Erdos77LocalWalsh

#print axioms Erdos77LocalWalsh.basis_difference
#print axioms Erdos77LocalWalsh.pinned_difference_zero
#print axioms Erdos77LocalWalsh.exact_child_covariance
