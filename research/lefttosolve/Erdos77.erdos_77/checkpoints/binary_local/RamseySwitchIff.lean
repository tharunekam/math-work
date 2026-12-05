prelude
import RamseySwitchSingle

namespace Erdos77SwitchRigidity

open Erdos77Binary (Cube origin dot dot_comm total total_mono mass)
open Erdos77BinarySwitch (phase sum_add sum_scale)

private noncomputable def base (n : Nat) (u x : Cube n) : Int :=
  @ite Int (x≠origin n ∧ u≠x) (Classical.propDecidable _) (phase (dot n u x)) 0

private theorem base_sum (n : Nat) (u : Cube n) (hu : u≠origin n) :
    total n (base n u)= -1-phase (dot n u u) := by
  classical
  have p (x : Cube n) : phase (dot n u x)=base n u x+
      (if x=origin n then 1 else 0)+(if x=u then phase (dot n u u) else 0) := by
    by_cases z : x=origin n
    · subst x
      rw [dot_comm n u (origin n),dot_zero]
      simp [base,Ne.symm hu,phase]
    by_cases eq : x=u
    · subst x
      simp [base,hu]
    simp [base,z,eq,Ne.symm eq]
  have h:=congrArg (total n) (funext p)
  rw [sum_add,sum_add,sum_single,sum_single,plain_row n u hu] at h
  omega

private def orientation (p e : Bool) : Int := if p=e then -1 else 1

private theorem sign_error (p r e d : Bool) :
    let obs:=indicator (((p ^^ r) ^^ d)=false)-indicator (((p ^^ r) ^^ d)=true)
    (-2*indicator (r=e)≤obs-orientation p e*phase d ∧ obs-orientation p e*phase d≤2*indicator (r=e)) := by
  cases p <;> cases r <;> cases e <;> cases d <;> simp [indicator,orientation,phase] <;> decide

private theorem perturb (n : Nat) (f : Cube n → Bool) (u x : Cube n) (hu : u≠origin n) (e : Bool) :
    let obs:=indicator (Edge n f false u x)-indicator (Edge n f true u x)
    let g:=orientation (f u) e*base n u x
    (-2*indicator (exceptional n f e x)≤obs-g ∧ obs-g≤2*indicator (exceptional n f e x)) := by
  dsimp only
  by_cases z : x=origin n
  · subst x
    simp [indicator,Edge,base,exceptional]
  by_cases eq : u=x
  · subst x
    by_cases ef : f u=e <;> simp [indicator,Edge,base,exceptional,hu,ef]
  simpa [Edge,shade,base,exceptional,z,eq,hu] using sign_error (f u) (f x) e (dot n u x)

/-- For any depth of switching, the actual degree error is at most twice the
number of exceptional nonzero vertices, plus the original baseline imbalance. -/
theorem balanced_of_few (n : Nat) (f : Cube n → Bool) (e : Bool) (u : Cube n) (hu : u≠origin n) :
    let d:=mass n (Edge n f false u)-mass n (Edge n f true u)
    let r:=mass n (exceptional n f e)
    (-2*r-2≤d ∧ d≤2*r+2) := by
  let s:=orientation (f u) e
  let t (x : Cube n):= (indicator (Edge n f false u x)-indicator (Edge n f true u x))-s*base n u x
  have row : total n t=(mass n (Edge n f false u)-mass n (Edge n f true u))-s*(-1-phase (dot n u u)) := by
    unfold t
    rw [sum_diff,sum_diff,sum_scale,base_sum n u hu]
    rfl
  have lo:=total_mono n (fun x => show -2*indicator (exceptional n f e x)≤t x from (perturb n f u x hu e).1)
  have hi:=total_mono n (fun x => show t x≤2*indicator (exceptional n f e x) from (perturb n f u x hu e).2)
  rw [row,sum_scale] at lo hi
  change -2*mass n (exceptional n f e)≤_ at lo
  change _≤2*mass n (exceptional n f e) at hi
  dsimp only
  have ss : s=1 ∨ s= -1 := by unfold s orientation; split <;> simp
  have dd : phase (dot n u u)=1 ∨ phase (dot n u u)= -1 := by cases dot n u u <;> simp [phase]
  rcases ss with l|l <;> rcases dd with r|r <;> rw [l,r] at lo hi <;> omega

/-- Exact classification on the true punctured vertex set. In dimension 36
and above, degree discrepancy four occurs precisely for constant switches
and switches of just one vertex, up to complementing all switching bits. -/
theorem balanced_iff_one_vertex (n : Nat) (wide : 36≤n) (f : Cube n → Bool) :
    (∀u, u≠origin n →
      let d:=mass n (Edge n f false u)-mass n (Edge n f true u)
      ((-4:Int)≤d ∧ d≤4)) ↔ (∃e : Bool, mass n (exceptional n f e)≤1) := by
  refine ⟨one_exception_of_balanced n wide f,?_⟩
  rintro ⟨e,he⟩ u hu
  have h:=balanced_of_few n f e u hu
  dsimp only at h ⊢
  omega

end Erdos77SwitchRigidity

#print axioms Erdos77SwitchRigidity.balanced_of_few
#print axioms Erdos77SwitchRigidity.balanced_iff_one_vertex
