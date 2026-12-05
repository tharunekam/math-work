prelude
import RamseySwitchWitness

namespace Erdos77SwitchRigidity

open Erdos77Binary (Cube origin dot dot_comm total total_one total_mono mass ind single_fiber)
open Erdos77BinarySwitch (phase sum_add sum_scale)

def exceptional (n : Nat) (f : Cube n → Bool) (e : Bool) (x : Cube n) : Prop := x≠origin n ∧ f x=e

private theorem count_split (n : Nat) (f : Cube n → Bool) (e : Bool) :
    count n f e=mass n (exceptional n f e)+indicator (f (origin n)=e) := by
  classical
  have pt (x : Cube n) : indicator (f x=e)=indicator (exceptional n f e x)+
      (if x=origin n then indicator (f (origin n)=e) else 0) := by
    by_cases z : x=origin n
    · subst x
      simp [indicator,exceptional]
    · by_cases eq : f x=e <;> simp [indicator,exceptional,z,eq]
  have q:=congrArg (total n) (funext pt)
  rw [sum_add,sum_single] at q
  change mass n (fun x => f x=e)=_ at q
  rw [mass_marked] at q
  exact q

theorem plain_row (n : Nat) (u : Cube n) (hu : u≠origin n) : total n (fun x => phase (dot n u x))=0 := by
  have pt (x : Cube n) : phase (dot n u x)=2*ind false (dot n u x)-1 := by cases dot n u x <;> rfl
  rw [funext pt,sum_diff,sum_scale,total_one,single_fiber n u hu false,Int.sub_self]

private theorem sign_flip (p r e d : Bool) (hp : p≠e) (h : r=e → d=false) :
    phase ((p ^^ r) ^^ d)=phase d-2*indicator (r=e) := by
  cases p <;> cases r <;> cases e <;> cases d <;> simp_all [phase,indicator]

/-- At an ordinary even mask orthogonal to the exceptional support, the
actual nonzero, loopless blue-minus-red degree equals minus twice the number
of nonzero exceptions, minus two. -/
theorem exact_mask_degree (n : Nat) (f : Cube n → Bool) (e : Bool) (u : Cube n)
    (hu : u≠origin n) (reg : f u≠e) (even : dot n u u=false)
    (ann : ∀x, f x=e → dot n u x=false) :
    mass n (Edge n f false u)-mass n (Edge n f true u)= -2*mass n (exceptional n f e)-2 := by
  have pt (x : Cube n) : phase (shade n f u x)=phase (dot n u x)-2*indicator (f x=e) :=
    sign_flip (f u) (f x) e (dot n u x) reg (ann x)
  have full:=degree_decomposition n f u hu
  have r0:=pt (origin n)
  rw [dot_comm n u (origin n),dot_zero] at r0
  change phase (shade n f u (origin n))=1-2*indicator (f (origin n)=e) at r0
  have diag : phase (shade n f u u)=1 := by
    unfold shade; rw [even]; cases f u <;> rfl
  rw [funext pt,sum_diff,sum_scale,plain_row n u hu,r0,diag] at full
  change 0-2*mass n (fun x => f x=e)=_ at full
  rw [mass_marked,count_split] at full
  omega

/-- Necessity of the exact cutoff: in every dimension n≥36 a switch with
degree differences at most 4 differs from a constant on at most one actual
vertex of the punctured graph. -/
theorem one_exception_of_balanced (n : Nat) (wide : 36≤n) (f : Cube n → Bool)
    (degrees : ∀u, u≠origin n →
      let d:=mass n (Edge n f false u)-mass n (Edge n f true u)
      ((-4:Int)≤d ∧ d≤4)) :
    ∃e : Bool, mass n (exceptional n f e)≤1 := by
  obtain ⟨e,small⟩:=actual_switch_sparse n f 4 (by decide) degrees
  obtain ⟨u,hu,reg,even,ann⟩:=ordinary_mask n f e wide (by omega)
  have h:=exact_mask_degree n f e u hu reg even ann
  have b:=degrees u hu
  exact ⟨e,by omega⟩

end Erdos77SwitchRigidity

#print axioms Erdos77SwitchRigidity.plain_row
#print axioms Erdos77SwitchRigidity.exact_mask_degree
#print axioms Erdos77SwitchRigidity.one_exception_of_balanced
