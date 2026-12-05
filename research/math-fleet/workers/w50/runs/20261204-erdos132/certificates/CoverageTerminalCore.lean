module
public import CoverageCore
public import CoverageRows
public import CoverageCatalogue
public section

namespace Erdos132.Coverage.Terminal
open Erdos132.Coverage
open Erdos132.Coverage.Catalogue

structure Row where
  parent : Id
  toSeven : Nat
  toEight : Nat
  toNine : Nat
  witness : Nat

/-- The row for each added site contributes exactly the edges whose larger
endpoint is that site. The old six-site code is decoded by its global ID. -/
@[expose] def edge (r : Row) (i j : Fin 9) : Fin 4 :=
  let a := (lower i j).val
  let b := (upper i j).val
  if b < 6 then packed 6 (codes r.parent) ⟨a % 6, Nat.mod_lt _ (by decide)⟩
    ⟨b % 6, Nat.mod_lt _ (by decide)⟩
  else if b = 6 then digit r.toSeven a
  else if b = 7 then digit r.toEight a
  else digit r.toNine a

@[expose] def target (r : Row) : Id := ⟨(r.witness % 65536) % 5525, Nat.mod_lt _ (by decide)⟩

/-- Both permutations and every coloured edge of the retained nine-site model. -/
@[expose] def Valid (r : Row) : Prop :=
  let f : Fin 9 → Fin 9 := site (by decide) r.witness
  sites r.parent = 6 ∧ kept r.parent = true ∧ sites (target r) = 9 ∧ kept (target r) = true ∧
  (∀ i j, f i = f j → i = j) ∧ (∀ i j, colour r.witness i = colour r.witness j → i = j) ∧
  ∀ i j : Fin 9, i ≠ j → edge r (f i) (f j) =
    colour r.witness (packed 9 (codes (target r)) (lower i j) (upper i j))

instance (r : Row) : Decidable (Valid r) := by unfold Valid; infer_instance

/-- Transfer a checked block to each of its actual terminal rows. -/
theorem sound (rows : List Row) (h : rows.all (fun r => decide (Valid r)) = true)
    (r : Row) (hr : r ∈ rows) : Valid r :=
  of_decide_eq_true ((List.all_eq_true.mp h) r hr)

end Erdos132.Coverage.Terminal

#print axioms Erdos132.Coverage.Terminal.sound
