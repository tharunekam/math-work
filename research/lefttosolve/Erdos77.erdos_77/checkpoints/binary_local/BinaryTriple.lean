prelude
import BinaryGraphCaps

namespace Erdos77Binary

private theorem dot_origin_left (n : Nat) (x : Cube n) : dot n (origin n) x = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨p,x⟩
    simp only [dot,origin,Bool.false_and,Bool.false_xor,ih]

/-- A pin has two repeated leading bit pairs and a zero suffix. -/
def pin (m : Nat) (a b : Bool) : Cube (m+4) := (a,a,b,b,origin m)

def blueTriple (m : Nat) (x : Cube (m+4)) : Prop :=
  Edge (m+4) false (pin m true false) x ∧
  Edge (m+4) false (pin m false true) x ∧
  Edge (m+4) false (pin m true true) x

theorem pins_form_triangle (m : Nat) :
    Edge (m+4) false (pin m true false) (pin m false true) ∧
    Edge (m+4) false (pin m true false) (pin m true true) ∧
    Edge (m+4) false (pin m false true) (pin m true true) := by
  simp [Edge, pin, Cube, origin, dot, dot_origin_left]

theorem triple_members (m : Nat) (a b c d : Bool) (x : Cube m) :
    blueTriple m (a,b,c,d,x) ↔ a=b ∧ c=d ∧ x ≠ origin m := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [blueTriple, Edge, pin, Cube, origin, dot, dot_origin_left, eq_comm]

private theorem mass_step (n : Nat) (P : Cube (n+1) → Prop) :
    mass (n+1) P = mass n (fun x => P (false,x)) + mass n (fun x => P (true,x)) := rfl

private theorem mass_false (n : Nat) : mass n (fun _ => False) = 0 := by
  induction n with
  | zero => exact if_neg (fun h => h)
  | succ n ih =>
    rw [mass_step, ih]
    rfl

/-- An adjacent blue triangle has exactly one quarter of the ambient cube minus four
common blue neighbors. The four deleted suffix-zero vertices are the origin and the pins. -/
theorem blue_triple_codegree (m : Nat) :
    mass (m+4) (blueTriple m) = 4*((2:Int)^m-1) := by
  repeat' rw [mass_step]
  simp only [triple_members, Bool.false_eq_true, Bool.true_eq_false, true_and,
    false_and, mass_false, vertices]
  omega

theorem triple_exceeds_eighth (m : Nat) (hm : 2 ≤ m) :
    (2:Int)^(m+4)/8+1 < mass (m+4) (blueTriple m) := by
  have g := Nat.pow_le_pow_of_le (a := 2) (by decide) hm
  have v : (4:Int) ≤ (2:Int)^m := Int.ofNat_le.mpr g
  rw [blue_triple_codegree]
  simp only [Int.pow_succ]
  omega

end Erdos77Binary

#print axioms Erdos77Binary.pins_form_triangle
#print axioms Erdos77Binary.triple_members
#print axioms Erdos77Binary.blue_triple_codegree
#print axioms Erdos77Binary.triple_exceeds_eighth
