import F6BitPropagation

namespace Green17FastPropagation.F6
open Green17FastPropagation

inductive Row where
  | red (j a : Nat)
  | blue (j a : Nat)
  | pair (j : Nat)
  | end277 | end276 | witness

def progression (m : Nat) (b : Bool) (a d : Nat) : Clause :=
  (List.range (m + 1)).map fun t => (a + t * d, b)

def Row.clause : Row → Clause
  | .red j a => progression 2 false a (j + 1)
  | .blue j a => progression 16 true a (j + 1)
  | .pair j => [(278 - 2 * (j + 1), false), (278 - (j + 1), false)]
  | .end277 => [(277, false)]
  | .end276 => [(276, false)]
  | .witness => (List.range 15).map fun j => (261 + j, true)

def Row.legal : Row → Bool
  | .red j a => decide (j < 277 / 2 ∧ a < 278 - 2 * (j + 1))
  | .blue j a => decide (j < 277 / 16 ∧ a < 278 - 16 * (j + 1))
  | .pair j => decide (j < 139)
  | .end277 | .end276 | .witness => true

def Model (f : Nat → Bool) : Prop :=
  ∀ r : Row, r.legal = true → ∃ l ∈ r.clause, f l.1 = l.2

def Cube (f : Nat → Bool) (guard : List Lit) : Prop := ∀ l ∈ guard, f l.1 = l.2

def Excluded (guard : List Lit) := ∀ f, Model f → Cube f guard → False

def valid (guard : List Lit) (rows : List Row) : Bool :=
  rows.all Row.legal && check (seed guard) (rows.map Row.clause)

theorem by_rows (guard : List Lit) (rows : List Row)
    (verified : valid guard rows = true) : Excluded guard := by
  intro f model cube
  obtain ⟨provenance, checked⟩ := Bool.and_eq_true_iff.mp verified
  apply check_contradiction (rows.map Row.clause) f (seed guard) (seed_correct guard f cube) _ checked
  intro c hc
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
  exact model r (List.all_eq_true.mp provenance r hr)

theorem fork (guard : List Lit) (cell : Nat)
    (yes : Excluded ((cell,true)::guard)) (no : Excluded ((cell,false)::guard)) : Excluded guard := by
  intro f model cube
  have extend (b : Bool) (h : f cell = b) : Cube f ((cell,b)::guard) := by
    intro l hl
    rcases List.mem_cons.mp hl with rfl | old
    · exact h
    · exact cube l old
  cases h : f cell with
  | false => exact no f model (extend false h)
  | true => exact yes f model (extend true h)

#print axioms by_rows
#print axioms fork
end Green17FastPropagation.F6
