prelude
import Init.Omega

namespace FleetHelpers.TwoMarkedVertices

/-- The two distinguished vertices precede every core vertex in the common ordering. -/
inductive Triple where
  | core (i j k : Nat)
  | single (side : Bool) (i j : Nat)
  | double (i : Nat)

inductive Quad where
  | core (i j k l : Nat)
  | single (side : Bool) (i j k : Nat)
  | double (i j : Nat)

def valid (n : Nat) : Quad → Prop
  | .core i j k l => i < j ∧ j < k ∧ k < l ∧ l < n
  | .single _ i j k => i < j ∧ j < k ∧ k < n
  | .double i j => i < j ∧ j < n

def allFour (edges : Triple → Prop) : Quad → Prop
  | .core i j k l => edges (.core i j k) ∧ edges (.core i j l) ∧
      edges (.core i k l) ∧ edges (.core j k l)
  | .single a i j k => edges (.core i j k) ∧ edges (.single a i j) ∧
      edges (.single a i k) ∧ edges (.single a j k)
  | .double i j => edges (.double i) ∧ edges (.double j) ∧
      edges (.single true i j) ∧ edges (.single false i j)

def noTetrahedron (n : Nat) (edges : Triple → Prop) : Prop :=
  ∀ q, valid n q → ¬ allFour edges q

def uncovered (edges : Triple → Prop) : Prop := ∀ i, ¬ edges (.double i)

def copy (side : Bool) (edges : Triple → Prop) : Triple → Prop
  | .core i j k => edges (.core i j k)
  | .single _ i j => edges (.single side i j)
  | .double _ => False

theorem copySafe {n : Nat} {edges : Triple → Prop} (safe : noTetrahedron n edges)
    (side : Bool) : noTetrahedron n (copy side edges) := by
  intro q h
  cases q with
  | core i j k l => exact safe (.core i j k l) h
  | single a i j k => exact safe (.single side i j k) h
  | double i j => intro tetra; exact tetra.1

theorem copyUncovered (side : Bool) (edges : Triple → Prop) : uncovered (copy side edges) := by
  intro i tetra
  exact tetra

/-- A maximal uncovered-pair graph has equal endpoint degrees. -/
theorem equalLinks {core left right cap : Nat}
    (tight : core+left+right=cap)
    (twoCopiesLeft : core+2*left≤cap)
    (twoCopiesRight : core+2*right≤cap) : left=right := by omega

#print axioms copySafe
#print axioms copyUncovered
#print axioms equalLinks
end FleetHelpers.TwoMarkedVertices
