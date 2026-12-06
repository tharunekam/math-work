module
public import Std
public section

namespace Erdos132.SparseNineTerminals

/-- Positions in the standard lexicographic upper triangular word. -/
@[expose] def position (n i j : Nat) : Nat :=
  let a := min i j
  let b := max i j
  a * (2*n-a-1) / 2 + (b-a-1)

/-- Packed assignments use the first edge as the least significant digit. -/
@[expose] def edge (word : Nat) (i j : Fin 9) : Nat :=
  word / 5^(position 9 i.val j.val) % 5

@[expose] def mapSite (sites : Nat) (i : Fin 5) : Fin 9 :=
  ⟨sites / 16^i.val % 16 % 9, by omega⟩

@[expose] def mapColour (colours : Nat) (i : Nat) : Nat :=
  colours / 8^i % 8

@[expose] def fourColour (shape : Nat) (i j : Fin 5) : Nat :=
  shape / 4^(position 5 i.val j.val) % 4

/-- Equality of the two respective radii to three distinct common points. -/
@[expose] def Circle (word : Nat) (v : Fin 5 → Fin 9) : Prop :=
  edge word (v 0) (v 2) = edge word (v 0) (v 3) ∧
  edge word (v 0) (v 2) = edge word (v 0) (v 4) ∧
  edge word (v 1) (v 2) = edge word (v 1) (v 3) ∧
  edge word (v 1) (v 2) = edge word (v 1) (v 4)

@[expose] def Fits (word shape : Nat) (v : Fin 5 → Fin 9) (c : Nat → Nat) : Prop :=
  (∀ i j : Fin 4, c i.val = c j.val → i=j) ∧
  ∀ i j : Fin 5, i<j → edge word (v i) (v j) = c (fourColour shape i j)

@[expose] def primary89 : Nat := 980880
@[expose] def primary133 : Nat := 711316

structure Row where
  word : Nat
  kind : Nat
  sites : Nat
  colours : Nat
  deriving Repr

@[expose] def Witness (r : Row) : Prop :=
  let v := mapSite r.sites
  let c := mapColour r.colours
  (∀ i j, v i = v j → i = j) ∧
  match r.kind with
  | 0 => Circle r.word v
  | 1 => Fits r.word primary89 v c
  | 2 => Fits r.word primary133 v c
  | _ => False

instance (r : Row) : Decidable (Witness r) := by
  unfold Witness
  dsimp only
  cases e : r.kind with
  | zero => dsimp [Circle]; infer_instance
  | succ k =>
    cases k with
    | zero => dsimp [Fits]; infer_instance
    | succ k =>
      cases k <;> dsimp [Fits] <;> infer_instance

@[expose] def check (rows : List Row) : Bool := rows.all (fun r => decide (Witness r))

theorem witness_mem {rows : List Row} (ok : check rows = true) (r : Row) (h : r ∈ rows) :
    Witness r := of_decide_eq_true (List.all_eq_true.mp ok r h)

end Erdos132.SparseNineTerminals
#print axioms Erdos132.SparseNineTerminals.witness_mem
