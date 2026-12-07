module
prelude
public import MarkedDistanceWord
public import Init.Data.List.Count
public section

namespace Erdos132.DenseProjection.MarkedJoin
open MarkedSpoke

structure Piece where
  root : Nat
  leftMask : Nat
  rightMask : Nat
  last : Nat
  leftRows : List Nat
  rightRows : List Nat

@[expose] def edges9 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),
   (1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),
   (2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(3,4),(3,5),(3,6),(3,7),(3,8),
   (4,5),(4,6),(4,7),(4,8),(5,6),(5,7),(5,8),(6,7),(6,8),(7,8)]

@[expose] def full (s : Piece) (x y c : Nat) : List Nat :=
  edges9.map fun e =>
    if e.2<7 then oldColour s.root e.1 e.2
    else if e.2=7 then spoke s.leftMask x e.1
    else if e.1=7 then c else spoke s.rightMask y e.1

@[expose] def balanced (word : List Nat) : Prop :=
  word.count 0=10 ∧ word.count 1=10 ∧ word.count 2=10

instance (word : List Nat) : Decidable (balanced word) := by unfold balanced; infer_instance

@[expose] def pack (word : List Nat) : Nat := word.foldr (fun c tail => c+5*tail) 0

@[expose] def lastColours (s : Piece) : List Nat :=
  if s.last=9 then [0,1,2] else [s.last]

@[expose] def check (bank : List Nat) (s : Piece) : Bool :=
  s.leftRows.all fun x => s.rightRows.all fun y => (lastColours s).all fun c =>
    let w := full s x y c
    decide (balanced w → pack w ∈ bank)

/-- Each accepted diagram sends every frequency-compatible pair from its entire
two unary domains to an explicit nine-site obstruction. -/
theorem in_bank {bank : List Nat} {s : Piece} (approved : check bank s=true)
    (x y c : Nat) (left : x∈s.leftRows) (right : y∈s.rightRows)
    (last : c∈lastColours s) (counts : balanced (full s x y c)) :
    pack (full s x y c)∈bank := by
  have first := List.all_eq_true.mp approved x left
  have second := List.all_eq_true.mp first y right
  exact (of_decide_eq_true (List.all_eq_true.mp second c last)) counts

end Erdos132.DenseProjection.MarkedJoin
#print axioms Erdos132.DenseProjection.MarkedJoin.in_bank
