prelude
import BinaryBent
import BinaryTripleException

namespace Erdos77BinarySwitch
open Erdos77Binary

/-- Full symmetric sign matrix before removing the origin or loops. -/
def entry (t : Nat) (u v : Cube (dim t)) : Int := phase (color t u v)

theorem entry_sign (t : Nat) (u v : Cube (dim t)) : entry t u v=1 ∨ entry t u v= -1 := by
  unfold entry
  cases color t u v <;> decide

theorem entry_symm (t : Nat) (u v : Cube (dim t)) : entry t u v = entry t v u := by
  unfold entry
  rw [color_comm t u v]

theorem full_row_sum (t : Nat) (u : Cube (dim t)) :
    total (dim t) (entry t u) = (2:Int)^t := by
  have f (x : Cube (dim t)) : entry t u x = phase (quadratic t u)*character t u x := by
    unfold entry color character
    cases quadratic t u <;> cases quadratic t x <;> cases dot (dim t) u x <;> rfl
  rw [funext f,sum_scale,quadratic_walsh]
  cases quadratic t u <;> simp [phase]

theorem full_gram_diag (t : Nat) (u : Cube (dim t)) :
    total (dim t) (fun x => entry t u x * entry t u x) = (2:Int)^(dim t) := by
  have f (x : Cube (dim t)) : entry t u x * entry t u x = 1 := by
    rcases entry_sign t u x with h|h <;> rw [h] <;> rfl
  rw [funext f,total_one]

private theorem add_eq_origin (n : Nat) (u v : Cube n) : add n u v = origin n ↔ u=v := by
  induction n with
  | zero => cases u; cases v; simp [add,origin]
  | succ n ih =>
    rcases u with ⟨p,u⟩
    rcases v with ⟨q,v⟩
    cases p <;> cases q <;> simp [Cube,add,origin,ih]

theorem full_gram_offdiag (t : Nat) (u v : Cube (dim t)) (hne : u≠v) :
    total (dim t) (fun x => entry t u x * entry t v x) = 0 := by
  let n:=dim t
  have f (x : Cube n) : entry t u x * entry t v x =
      phase ((quadratic t u ^^ quadratic t v) ^^ dot n (add n u v) x) := by
    unfold entry color
    dsimp only [n]
    rw [dot_xor]
    cases quadratic t u <;> cases quadratic t v <;> cases quadratic t x <;>
      cases dot (dim t) u x <;> cases dot (dim t) v x <;> rfl
  dsimp only [n] at f
  rw [funext f]
  exact total_character _ _ _ (fun h => hne ((add_eq_origin _ u v).mp h))

/-- All triples have explicitly signed square-root correlation, including repeated rows
and any row at the origin. -/
theorem triple_correlation (t : Nat) (u v w : Cube (dim t)) :
    total (dim t) (fun x => entry t u x * entry t v x * entry t w x) =
      phase ((quadratic t u ^^ quadratic t v) ^^ quadratic t w) *
      (phase (quadratic t (add (dim t) (add (dim t) u v) w))*(2:Int)^t) := by
  let n:=dim t
  have f (x : Cube n) : entry t u x * entry t v x * entry t w x =
      phase ((quadratic t u ^^ quadratic t v) ^^ quadratic t w) *
        character t (add n (add n u v) w) x := by
    unfold entry color character
    dsimp only [n]
    simp only [dot_xor]
    cases quadratic t u <;> cases quadratic t v <;> cases quadratic t w <;>
      cases quadratic t x <;> cases dot (dim t) u x <;> cases dot (dim t) v x <;>
      cases dot (dim t) w x <;> rfl
  dsimp only [n] at f
  rw [funext f,sum_scale,quadratic_walsh]

theorem triple_square (t : Nat) (u v w : Cube (dim t)) :
    let s := total (dim t) (fun x => entry t u x * entry t v x * entry t w x)
    s*s = (2:Int)^(dim t) := by
  dsimp only
  rw [triple_correlation]
  have power : (2:Int)^t * (2:Int)^t = (2:Int)^(dim t) := by
    rw [dim_eq,show 2*t=t+t by omega,Int.pow_add]
  cases ((quadratic t u ^^ quadratic t v) ^^ quadratic t w) <;>
    cases (quadratic t (add (dim t) (add (dim t) u v) w)) <;>
    simp [phase,power,Int.neg_mul_neg]

end Erdos77BinarySwitch

#print axioms Erdos77BinarySwitch.entry_sign
#print axioms Erdos77BinarySwitch.entry_symm
#print axioms Erdos77BinarySwitch.full_row_sum
#print axioms Erdos77BinarySwitch.full_gram_diag
#print axioms Erdos77BinarySwitch.full_gram_offdiag
#print axioms Erdos77BinarySwitch.triple_correlation
#print axioms Erdos77BinarySwitch.triple_square
