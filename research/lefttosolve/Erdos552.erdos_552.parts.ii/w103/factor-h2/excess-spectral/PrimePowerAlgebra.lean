import PrimeCirculantPower
import CubicProjectors

/-! Matrix power and column-sum identities used by the prime square-root argument. -/
namespace Ramsey552.PrimePowerAlgebra
open Lean.Grind PivotTrace PrimeInvolution PrimeWalkTrace CubicProjectors
variable {p:Nat} [NeZero p] {I:Type} [DecidableEq I]

theorem assoc (t : List I) (A B C : Matrix I (Fin p)) :
    mul t (mul t A B) C=mul t A (mul t B C) := by
  funext i j
  have left (u : I) : mul t A B i u*C u j=total t (fun v=>A i v*B v u*C u j) := by
    unfold mul
    rw [congr t (fun v=>show A i v*B v u*C u j=C u j*(A i v*B v u) by grind +ring),scale]
    grind +ring
  have right (v : I) : A i v*mul t B C v j=total t (fun u=>A i v*B v u*C u j) := by
    unfold mul
    rw [congr t (fun u=>show A i v*B v u*C u j=A i v*(B v u*C u j) by grind +ring),scale]
  change total t (fun u=>mul t A B i u*C u j)=total t (fun v=>A i v*mul t B C v j)
  rw [congr t left,congr t right,exchanges]

theorem power_add (t:List I) (nd:t.Nodup) (full:∀i,i∈t) (A:Matrix I (Fin p)) (a b:Nat) :
    mul t (power t A a) (power t A b)=power t A (a+b) := by
  induction a with
  | zero =>
    rw [Nat.zero_add]
    funext i j;exact diag_left t nd full _ _ _
  | succ a ih =>
    rw [Nat.succ_add,power,power,assoc,ih]

theorem power_one (t:List I) (nd:t.Nodup) (full:∀i,i∈t) (A:Matrix I (Fin p)) :
    power t A 1=A := by funext i j;exact diag_right t nd full _ _ _

theorem power_square (t:List I) (nd:t.Nodup) (full:∀i,i∈t) (A:Matrix I (Fin p)) (a:Nat) :
    power t (mul t A A) a=power t A (2*a) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have two : power t A 2=mul t A A := by change mul t A (power t A 1)=_;rw [power_one t nd full]
    change mul t (mul t A A) (power t (mul t A A) a)=_
    rw [ih,←two,power_add t nd full,show 2+2*a=2*(a+1) by omega]

omit [DecidableEq I] in
theorem column_product (t:List I) (A B:Matrix I (Fin p)) (a b:Fin p)
    (ca:∀j,total t (fun i=>A i j)=a) (cb:∀j,total t (fun i=>B i j)=b) (j:I) :
    total t (fun i=>mul t A B i j)=a*b := by
  unfold mul;rw [exchanges]
  have row (u:I) : total t (fun i=>A i u*B u j)=a*B u j := by
    rw [congr t (fun i=>show A i u*B u j=B u j*A i u by grind +ring),scale,ca];grind +ring
  rw [congr t row,scale,cb]

theorem column_power (t:List I) (nd:t.Nodup) (full:∀i,i∈t)
    (A:Matrix I (Fin p)) (k:Fin p) (ca:∀j,total t (fun i=>A i j)=k) (a:Nat) (j:I) :
    total t (fun i=>power t A a i j)=k^a := by
  induction a generalizing j with
  | zero =>
    change total t (fun i=>delta (F:=Fin p) i j)=_
    rw [Lean.Grind.Fin.pow_zero];exact PrimePivot.marker t j 1 nd (full j)
  | succ a ih =>
    change total t (fun i=>mul t A (power t A a) i j)=_
    rw [column_product t A (power t A a) k (k^a) ca ih,Lean.Grind.Fin.pow_succ];grind +ring

end Ramsey552.PrimePowerAlgebra
