module
prelude
public import DenseAllSix
public import Init.Data.List.Range
public import Init.Data.List.Lemmas
public import Init.Omega
public section

namespace Erdos132.DenseProjection.OrdinarySeed
open Erdos132.DenseProjection.AllSix

/-- A base word is in catalogue edge order (least significant two bits first).
The new vertex has a ternary row in vertex order. -/
@[expose] def extended (order root row i j : Nat) : Nat :=
  if i=order then row / 3^j % 3
  else if j=order then row / 3^i % 3
  else
    let a := min i j
    let b := max i j
    root / 4^(a*(2*order-a-1)/2+(b-a-1)) % 4

/-- Vertex labels are packed in six least-significant-first base-eight places. -/
@[expose] def atVertex (chart slot : Nat) : Nat := chart / 8^slot % 8

@[expose] def selectedWord (order root row chart : Nat) : Nat :=
  encoded (edges6.map fun e =>
      extended order root row (atVertex chart e.1) (atVertex chart e.2))

structure Evidence where
  order : Nat
  root : Nat
  layouts : List Nat
  positive : List Nat
  selectors : Array (Array Nat)

@[expose] def selector (s : Evidence) (row : Nat) : Nat :=
  s.selectors[row/64]![row%64]!

@[expose] def permitted (s : Evidence) (row : Nat) : Bool :=
  decide (row∈s.positive)

@[expose] def check (s : Evidence) (row : Nat) : Bool :=
  permitted s row || (decide (selector s row∈s.layouts) &&
    !recognizes (selectedWord s.order s.root row (selector s row)))

@[expose] def chartVertices (c : Nat) : List Nat := (List.range 6).map (atVertex c)

@[expose] def legal (s : Evidence) : Bool :=
  s.layouts.all fun c => decide (chartVertices c).Nodup &&
    (chartVertices c).all (fun v => decide (v≤s.order))

theorem required_layout (s : Evidence) (typed : legal s=true) (c : Nat) (inside : c∈s.layouts) :
    (chartVertices c).Nodup ∧ ∀ v∈chartVertices c, v≤s.order := by
  have row := List.all_eq_true.mp typed c inside
  obtain ⟨u,all⟩ := Bool.and_eq_true.mp row
  exact ⟨of_decide_eq_true u,fun v hv => of_decide_eq_true (List.all_eq_true.mp all v hv)⟩

/-- Exhaustive root arithmetic requires just the six-site classifier on
the explicitly named six-subsets. No assumptions about five or seven sites enter. -/
theorem permitted_of_check (s : Evidence) (row : Nat) (checked : check s row=true)
    (geometric : ∀ c ∈ s.layouts, recognizes (selectedWord s.order s.root row c)=true) :
    row∈s.positive := by
  by_cases occurs : row∈s.positive
  · exact occurs
  · have absent : permitted s row=false := by simp [permitted,occurs]
    rw [check,absent,Bool.false_or,Bool.and_eq_true] at checked
    obtain ⟨membership,nonmembership⟩ := checked
    have actual := geometric (selector s row) (of_decide_eq_true membership)
    simp [actual] at nonmembership

end Erdos132.DenseProjection.OrdinarySeed
#print axioms Erdos132.DenseProjection.OrdinarySeed.permitted_of_check
