prelude
import RamseySwitchRigidity

namespace Erdos77SwitchRigidity

open Erdos77Binary (Cube origin dot total mass total_one)
open Erdos77BinarySwitch (phase sum_add sum_scale)

def shade (n : Nat) (f : Cube n → Bool) (u x : Cube n) : Bool :=
  (f u ^^ f x) ^^ dot n u x

def Edge (n : Nat) (f : Cube n → Bool) (c : Bool) (u x : Cube n) : Prop :=
  u≠origin n ∧ x≠origin n ∧ u≠x ∧ shade n f u x=c

noncomputable def indicator (P : Prop) : Int := @ite Int P (Classical.propDecidable P) 1 0

theorem edge_symm {n : Nat} {f : Cube n → Bool} {c : Bool} {u v : Cube n} (h : Edge n f c u v) :
    Edge n f c v u := by
  refine ⟨h.2.1,h.1,Ne.symm h.2.2.1,?_⟩
  unfold shade
  rw [Erdos77Binary.dot_comm n v u,Bool.xor_comm (f v) (f u)]
  exact h.2.2.2

theorem partition {n : Nat} (f : Cube n → Bool) {u v : Cube n} (hu : u≠origin _) (hv : v≠origin _) (ne : u≠v) :
    Edge n f false u v ↔ ¬Edge n f true u v := by
  cases eq : shade n f u v <;> simp [Edge,hu,hv,ne,eq]

private theorem phase_vals (b : Bool) : phase b=1 ∨ phase b= -1 := by cases b <;> decide

private theorem separate (n : Nat) (f : Cube n → Bool) (u : Cube n) :
    total n (fun x => phase (shade n f u x))=phase (f u)*walsh n (fun x => phase (f x)) u := by
  have pt (x : Cube n) :
      phase (shade n f u x)=phase (f u)*(phase (dot n u x)*phase (f x)) := by
    unfold shade
    cases f u <;> cases f x <;> cases dot n u x <;> rfl
  rw [funext pt,sum_scale]
  rfl

/-- The full switched row and its actual loopless blue-minus-red degree differ
precisely by the two deleted entries at the origin and the pinned vertex. -/
theorem degree_decomposition (n : Nat) (f : Cube n → Bool) (u : Cube n) (hu : u≠origin n) :
    total n (fun x => phase (shade n f u x)) =
      mass n (Edge n f false u)-mass n (Edge n f true u)+
      phase (shade n f u (origin n))+phase (shade n f u u) := by
  classical
  have pt (x : Cube n) : phase (shade n f u x) =
      indicator (Edge n f false u x)-indicator (Edge n f true u x)+
      (if x=origin n then phase (shade n f u (origin n)) else 0)+
      (if x=u then phase (shade n f u u) else 0) := by
    by_cases xz : x=origin n
    · subst x
      simp [Edge,indicator,Ne.symm hu]
    by_cases xu : x=u
    · subst x
      simp [Edge,indicator,hu]
    cases col : shade n f u x <;> simp [Edge,indicator,xz,xu,Ne.symm xu,hu,col,phase]
  rw [funext pt,sum_add,sum_add,sum_diff,sum_single,sum_single]
  rfl

/-- Degree balance on the actual punctured graph forces the switching function
to be constant off a set whose cardinality is bounded independently of n. -/
theorem actual_switch_sparse (n : Nat) (f : Cube n → Bool) (B : Int) (B0 : 0≤B)
    (degrees : ∀u, u≠origin n →
      let d:=mass n (Edge n f false u)-mass n (Edge n f true u)
      (-B≤d ∧ d≤B)) : ∃b : Bool, 2*count n f b≤(B+2)*(B+2) := by
  apply sparse_switch n f (B+2) (by omega)
  intro u hu
  have d:=degree_decomposition n f u hu
  rw [separate] at d
  have bound:=degrees u hu
  have z:=phase_vals (shade n f u (origin n))
  have v:=phase_vals (shade n f u u)
  rcases phase_vals (f u) with plus|minus
  · rw [plus,Int.one_mul] at d
    omega
  · rw [minus,Int.neg_one_mul] at d
    omega

end Erdos77SwitchRigidity

#print axioms Erdos77SwitchRigidity.edge_symm
#print axioms Erdos77SwitchRigidity.partition
#print axioms Erdos77SwitchRigidity.degree_decomposition
#print axioms Erdos77SwitchRigidity.actual_switch_sparse
