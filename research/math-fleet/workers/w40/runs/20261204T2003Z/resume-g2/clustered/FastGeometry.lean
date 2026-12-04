import InverseTriples
import InversePairs
import GroupClause
namespace W40FastGeometry
open W40Coloring W40Atoms W40Rules W40Dense W40Bridge W40PackedBoard
theorem atom_inverse {x : Atom} (h : supported x) : forward (denseIndex x) = encode x := by
  rcases x with ⟨a,b,c⟩ | ⟨t,a,b⟩
  · have h1 := List.all_eq_true.mp (allTriples a) b (List.mem_finRange _)
    have h2 := List.all_eq_true.mp h1 c (List.mem_finRange _)
    exact (of_decide_eq_true h2) h.1 h.2
  · exact pairInverse t a b h.1 h.2

def valid (units : List W40Rules.Unit) (r : Rule) : Bool :=
  decide (r.Valid units) && r.clause.all fun l => decide (supported l.1)

theorem admissible_eq (units : List W40Rules.Unit) (r : Rule) :
    admissible units r = valid units r := by
  have he : (fun l : Atom × Bool => decide (supported l.1) && (forward (denseIndex l.1) == encode l.1)) =
      (fun l : Atom × Bool => decide (supported l.1)) := by
    funext l
    by_cases hs : supported l.1
    · simp [hs, atom_inverse hs]
    · simp [hs]
  rw [admissible,valid,he]

def clause (first second : Bool) (i : Nat) : List Lit :=
  match W40Direct.fromRecord (W40Ordinal.ruleAt first second i) with
  | some r => if valid (W40Cases.unitsFor first second) r then denseClause r else [(0,false),(0,true)]
  | none => [(0,false),(0,true)]

theorem clause_eq (first second : Bool) (i : Nat) :
    W40Grouped.clause first second i = clause first second i := by
  unfold W40Grouped.clause clause
  cases W40Direct.fromRecord (W40Ordinal.ruleAt first second i) with
  | none => rfl
  | some r => simp only [admissible_eq]; rfl

def pages (first second : Bool) (group : Nat) (cube : List Lit) : List (List (List Lit)) :=
  ((W40ClusterGroups.pieces group).map (List.map (clause first second))) ++ [cube.map fun l => [l]]

theorem pages_eq (first second : Bool) (group : Nat) (cube : List Lit) :
    W40Grouped.pages first second group cube = pages first second group cube := by
  simp only [W40Grouped.pages,pages,funext (clause_eq first second)]

end W40FastGeometry

#print axioms W40FastGeometry.atom_inverse
#print axioms W40FastGeometry.pages_eq
