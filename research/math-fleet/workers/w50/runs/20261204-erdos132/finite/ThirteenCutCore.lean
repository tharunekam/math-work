import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Fin

namespace Erdos132.ThirteenCuts

open Finset
abbrev Vertex := Fin 13

/-- Each octal digit is the colour of a lexicographically ordered pair. -/
structure Cut where
  word : Nat
  deletion : Nat
  missing : Nat
  deriving DecidableEq, Repr

def colour (word : Nat) (i j : Vertex) : Nat :=
  let index := i.val*(25-i.val)/2 + (j.val-i.val-1)
  (word >>> (3*index)) % 8

def sites (q : Cut) : Finset Vertex := univ.filter fun i => q.deletion.testBit i.val = false

def Good (q : Cut) : Prop :=
  (sites q).card=10 ∧ q.missing<7 ∧
  ∀ i j : Vertex, i ∈ sites q → j ∈ sites q → i<j →
    colour q.word i j < 7 ∧ colour q.word i j ≠ q.missing

instance (q : Cut) : Decidable (Good q) := by unfold Good; infer_instance
def checked (q : Cut) : Bool := decide (Good q)

theorem of_member {q : Cut} {qs : List Cut} (h : qs.all checked=true) (member : q∈qs) :
    Good q := of_decide_eq_true (List.all_eq_true.mp h q member)

end Erdos132.ThirteenCuts
#print axioms Erdos132.ThirteenCuts.of_member
