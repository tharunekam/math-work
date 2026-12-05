module
public import CanonicalRestriction
public import CoverageCore
public section
namespace Erdos132.Coverage.CanonicalMasks
open CanonicalRestriction

abbrev Matrix := Fin 6 → Fin 6 → Colour
abbrev Lookup := Nat → Option (List Nat)

@[expose] def view (g : Matrix) (p : Fin 6 → Fin 6) : List Colour × List Colour :=
  let e := fun (i j : Fin 6) => g (p i) (p j)
  ([e 0 1,e 0 2,e 0 3,e 0 4,e 1 2,e 1 3,e 1 4,e 2 3,e 2 4,e 3 4],
   [e 0 5,e 1 5,e 2 5,e 3 5,e 4 5])

@[expose] def permits (table : Lookup) (base row : List Colour) : Bool :=
  let part := key base row
  match table part.1 with
  | none => true
  | some rows => decide (part.2 ∈ rows)

theorem permits_map (table : Lookup) (q : Colour → Colour) (inj : ∀ a b, q a = q b → a = b)
    (base row : List Colour) : permits table (base.map q) (row.map q) = permits table base row := by
  simp only [permits, key_map q inj]

@[expose] def model (code : Nat) : Matrix :=
  fun i j => packed 6 code (lower i j) (upper i j)

@[expose] def test (table : Lookup) (code : Nat) (order : List (Fin 6)) : Bool :=
  let part := view (model code) (fun i => order[i.val]?.getD 0)
  permits table part.1 part.2

/-- This constructor expresses the full relabelling of an ordered induced six-site pattern.
The order is recorded on sites of the known model and the palette is independently injective. -/
structure Placement (code : Nat) (base row : List Colour) where
  order : List (Fin 6)
  length : order.length = 6
  distinct : order.Nodup
  palette : Colour → Colour
  injective : ∀ a b, palette a = palette b → a = b
  base_eq : base = (view (model code) (fun i => order[i.val]?.getD 0)).1.map palette
  row_eq : row = (view (model code) (fun i => order[i.val]?.getD 0)).2.map palette

theorem placement_permits (table : Lookup) (code : Nat) (h : orders (test table code) 6 [] = true)
    (base row : List Colour) (placed : Placement code base row) : permits table base row = true := by
  obtain ⟨order, len, distinct, palette, injective, hb, hr⟩ := placed
  rw [hb, hr, permits_map _ _ injective]
  exact orders_sound (test table code) h order len distinct

end Erdos132.Coverage.CanonicalMasks
#print axioms Erdos132.Coverage.CanonicalMasks.placement_permits
