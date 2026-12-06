prelude
import BinaryGraphCaps

namespace Erdos77BinarySwitch

open Erdos77Binary

/-- Group coordinates in pairs for a nondegenerate quadratic Boolean form. -/
def dim : Nat → Nat
  | 0 => 0
  | t+1 => dim t+2

def phase : Bool → Int | false => 1 | true => -1

def quadratic : (t : Nat) → Cube (dim t) → Bool
  | 0, _ => false
  | t+1, (r,s,x) => (r && s) ^^ quadratic t x

def character (t : Nat) (u x : Cube (dim t)) : Int :=
  phase (quadratic t x ^^ dot (dim t) u x)

theorem dim_eq (t : Nat) : dim t = 2*t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [dim, ih, Nat.mul_succ]

theorem sum_scale (n : Nat) (c : Int) (f : Cube n → Int) :
    total n (fun x => c*f x) = c * total n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total, ih, Int.mul_add]

theorem sum_add (n : Nat) (f g : Cube n → Int) :
    total n (fun x => f x+g x) = total n f+total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

private theorem four_slices (n : Nat) (f : Cube (n+2) → Int) :
    total (n+2) f =
      (total n (fun x => f (false,false,x)) + total n (fun x => f (false,true,x))) +
      (total n (fun x => f (true,false,x)) + total n (fun x => f (true,true,x))) := rfl

/-- Exact Walsh transform of the quadratic switching function on every frequency. -/
theorem quadratic_walsh (t : Nat) (u : Cube (dim t)) :
    total (dim t) (character t u) = phase (quadratic t u)*(2:Int)^t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rcases u with ⟨p,q,u⟩
    have slice (r s : Bool) :
        (fun x => character (t+1) (p,q,u) (r,s,x)) =
        (fun x => phase (((r && s) ^^ (p && r)) ^^ (q && s)) * character t u x) := by
      funext x
      unfold character
      simp only [quadratic,dim,dot]
      cases p <;> cases q <;> cases r <;> cases s <;>
        cases quadratic t x <;> cases dot (dim t) u x <;> rfl
    refine (four_slices (dim t) (character (t+1) (p,q,u))).trans ?_
    simp only [slice,sum_scale,ih,quadratic,Int.pow_succ]
    cases p <;> cases q <;> cases quadratic t u <;> simp [phase] <;> omega

/-- Each shifted quadratic character has one of the two square-root correlation values. -/
theorem walsh_two_values (t : Nat) (s : Bool) (u : Cube (dim t)) :
    total (dim t) (fun x => phase s * character t u x) = (2:Int)^t ∨
    total (dim t) (fun x => phase s * character t u x) = -((2:Int)^t) := by
  rw [sum_scale,quadratic_walsh]
  cases s <;> cases quadratic t u <;> simp [phase]

def color (t : Nat) (u v : Cube (dim t)) : Bool :=
  (quadratic t u ^^ quadratic t v) ^^ dot (dim t) u v

/-- Seidel switching of the binary dot-product graph, on its nonzero vertices. -/
def Edge (t : Nat) (s : Bool) (u v : Cube (dim t)) : Prop :=
  u ≠ origin (dim t) ∧ v ≠ origin (dim t) ∧ u ≠ v ∧ color t u v = s

theorem color_comm (t : Nat) (u v : Cube (dim t)) : color t u v = color t v u := by
  unfold color
  rw [dot_comm (dim t) u v, Bool.xor_comm (quadratic t u) (quadratic t v)]

theorem edge_partition {t : Nat} {u v : Cube (dim t)}
    (hu : u≠origin _) (hv : v≠origin _) (hne : u≠v) : Edge t false u v ↔ ¬Edge t true u v := by
  cases h : color t u v <;> simp [Edge,hu,hv,hne,h]

end Erdos77BinarySwitch

#print axioms Erdos77BinarySwitch.dim_eq
#print axioms Erdos77BinarySwitch.quadratic_walsh
#print axioms Erdos77BinarySwitch.walsh_two_values
#print axioms Erdos77BinarySwitch.color_comm
#print axioms Erdos77BinarySwitch.edge_partition
