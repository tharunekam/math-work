module
prelude
public import DenseProjection
public import Init.Data.List.Range
public section

namespace Erdos132.DenseProjection

/-- Lexicographic upper-triangle order on six labelled vertices. -/
@[expose] def edges6 : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

/-- The geometric catalogue stores two low-to-high bits per edge of the upper triangle. -/
@[expose] def edgeColour (root u v : Nat) : Nat :=
  let lo := min u v
  let hi := max u v
  let ord := lo * (12-lo-1) / 2 + (hi-lo-1)
  root / (4^ord) % 4

@[expose] def selectDigits (mask : Nat) (xs : List Nat) : List Nat :=
  match xs with
  | [] => []
  | x::rest =>
    let tail := selectDigits (mask/2) rest
    if mask%2=1 then x::tail else tail

@[expose] def chartWord (root : Nat) (order : List Nat) : List Nat :=
  edges6.map fun e => edgeColour root (order.getD e.1 0) (order.getD e.2 0)

/-- A table row rejects only the specified partial normalized patterns. -/
@[expose] def accepts (forbidden : Nat → Nat → Bool) (masks : List Nat)
    (root : Nat) (order : List Nat) : Bool :=
  let word := chartWord root order
  masks.all fun m => !(forbidden m (encoded (selectDigits m word)))

/-- Independently certified absence on an input template transfers to every labelling
    of the six sites, including all permutations of the distance labels. -/
theorem forbidden_absent (forbidden : Nat → Nat → Bool) (masks : List Nat)
    (root mask : Nat) (order : List Nat) (len : order.length=6)
    (unique : order.Nodup) (avail : ∀ a ∈ order, a ∈ List.range 6)
    (used : mask∈masks)
    (checked : (charts 6 (List.range 6)).all (accepts forbidden masks root) = true) :
    forbidden mask (encoded (selectDigits mask (chartWord root order))) = false := by
  have h := oracle_of_all (accepts forbidden masks root) (List.range 6) order 6 len unique avail checked
  change (masks.all (fun m => !(forbidden m (encoded (selectDigits m (chartWord root order)))))) = true at h
  have d := List.all_eq_true.mp h mask used
  cases eq : forbidden mask (encoded (selectDigits mask (chartWord root order))) <;> simp [eq] at *

end Erdos132.DenseProjection
#print axioms Erdos132.DenseProjection.forbidden_absent
