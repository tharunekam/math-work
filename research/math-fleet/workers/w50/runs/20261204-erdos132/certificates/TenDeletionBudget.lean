module
public import Init
public section

namespace Erdos132.TenDeletionBudget

abbrev Colour := Fin 4
abbrev Vertex := Fin 9
abbrev Vector := Colour → Nat

@[expose] def vector (a b c d : Nat) (r : Colour) : Nat :=
  match r.val with | 0 => a | 1 => b | 2 => c | _ => d

@[expose] def counts (model : Colour) : Vector :=
  match model.val with
  | 0 => vector 6 9 15 6
  | 1 => vector 9 9 9 9
  | 2 => vector 6 6 18 6
  | _ => vector 9 4 7 16

@[expose] def degree (model : Colour) (i : Vertex) : Vector :=
  match model.val with
  | 0 => match i.val with
    | 0 => vector 3 2 2 1
    | 1 => vector 3 2 2 1
    | 2 => vector 3 2 2 1
    | 3 => vector 1 2 3 2
    | 4 => vector 1 2 3 2
    | 5 => vector 1 2 3 2
    | 6 => vector 0 2 5 1
    | 7 => vector 0 2 5 1
    | _ => vector 0 2 5 1
  | 1 => match i.val with
    | 0 => vector 2 2 2 2
    | 1 => vector 2 2 2 2
    | 2 => vector 2 2 2 2
    | 3 => vector 2 2 2 2
    | 4 => vector 2 2 2 2
    | 5 => vector 2 2 2 2
    | 6 => vector 2 2 2 2
    | 7 => vector 2 2 2 2
    | _ => vector 2 2 2 2
  | 2 => match i.val with
    | 0 => vector 3 1 4 0
    | 1 => vector 1 2 4 1
    | 2 => vector 0 1 4 3
    | 3 => vector 3 1 4 0
    | 4 => vector 3 1 4 0
    | 5 => vector 0 1 4 3
    | 6 => vector 0 1 4 3
    | 7 => vector 1 2 4 1
    | _ => vector 1 2 4 1
  | _ => match i.val with
    | 0 => vector 2 2 2 2
    | 1 => vector 2 2 2 2
    | 2 => vector 2 1 2 3
    | 3 => vector 2 1 2 3
    | 4 => vector 2 2 1 3
    | 5 => vector 2 0 2 4
    | 6 => vector 2 0 2 4
    | 7 => vector 2 0 1 5
    | _ => vector 2 0 0 6

@[expose] def colours : List Colour := [0, 1, 2, 3]
@[expose] def vertices : List Vertex := List.finRange 9

@[expose] def squareTotal (v : Vector) := (v 0)^2 + (v 1)^2 + (v 2)^2 + (v 3)^2

@[expose] def allowed (s : Nat) : Bool := [378,324,432,402].contains s

/-- The four counts after adjoining a point and deleting old vertex i.
The edge between i and the new point was included in the added counts. -/
@[expose] def afterDelete (model : Colour) (extra : Vector) (i : Vertex) (r : Colour) : Vector :=
  fun c => (counts model c + extra c) - degree model i c - (if r = c then 1 else 0)

@[expose] def possible (m : Colour) (extra : Vector) (i : Vertex) (r : Colour) : Bool :=
  decide (0 < extra r) && allowed (squareTotal (afterDelete m extra i r))

/-- Every other colour is impossible for the edge to the new point. -/
@[expose] def forced (m : Colour) (extra : Vector) (r : Colour) (i : Vertex) : Bool :=
  colours.all (fun s => (s == r) || !(possible m extra i s))

@[expose] def viable (m : Colour) (extra : Vector) : Bool :=
  (vertices.all fun i => colours.any (possible m extra i)) &&
    colours.all (fun r => decide ((vertices.filter (forced m extra r)).length ≤ extra r))

@[expose] def grid (m : Colour) (a : Nat) : Bool :=
  (List.range (10-a)).all fun b =>
    (List.range (10-a-b)).all fun c =>
      !(viable m (vector a b c (9-a-b-c)))

set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem check0 : (List.range 10).all (grid 0) = true := by decide
private theorem check1 : (List.range 10).all (grid 1) = true := by decide
private theorem check2 : (List.range 10).all (grid 2) = true := by decide
private theorem check3 : (List.range 10).all (grid 3) = true := by decide

private theorem colourCases : ∀ r : Colour, r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by decide

theorem no_viable (m : Colour) (v : Vector) (sum : v 0+v 1+v 2+v 3 = 9) :
    viable m v = false := by
  have root : (List.range 10).all (grid m) = true := by
    rcases colourCases m with rfl | rfl | rfl | rfl
    · exact check0
    · exact check1
    · exact check2
    · exact check3
  have a := List.all_eq_true.mp root (v 0) (List.mem_range.mpr (by omega))
  have b := List.all_eq_true.mp a (v 1) (List.mem_range.mpr (by omega))
  have c := List.all_eq_true.mp b (v 2) (List.mem_range.mpr (by omega))
  have rem : 9-v 0-v 1-v 2 = v 3 := by omega
  have vec : vector (v 0) (v 1) (v 2) (9-v 0-v 1-v 2) = v := by
    rw [rem]
    funext r
    rcases colourCases r with rfl | rfl | rfl | rfl <;> rfl
  simpa only [vec, Bool.not_eq_true'] using c

end Erdos132.TenDeletionBudget

#print axioms Erdos132.TenDeletionBudget.no_viable
