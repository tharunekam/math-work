prelude
import Init.Data.List.FinRange
import Init.Data.Array.Lemmas
import Init.Data.Int.Lemmas

/-! Reflection rule for integer incidence certificates on a 27-point partial system.
The final theorem turns a true Boolean check into explicit integral combinations
of the supplied block columns for 3e₀ and all 26 differences eⱼ − e₀. -/

namespace IncidenceSpanReflection

abbrev Block := Nat × Nat × Nat

/-- The ordinary unsigned-incidence matrix, represented by the incident column
numbers for each of the 27 rows. -/
def incidenceRows (blocks : Array Block) : List (List Nat) :=
  (List.range 27).map fun i => (List.range blocks.size).filter fun k =>
    let (x, y, z) := blocks.getD k (0, 0, 0)
    i == x || i == y || i == z

/-- The product of a sparse incidence matrix with integer column weights. -/
def productColumn (rows : List (List Nat)) (w : Array Int) : List Int :=
  rows.map fun ids => ids.foldl (fun s i => s + w.getD i 0) 0

/-- Column 0 is 3e₀ and each column j > 0 is eⱼ − e₀. -/
def targetColumn (j : Fin 27) : List Int :=
  (List.range 27).map fun i =>
    if j.val == 0 then (if i == 0 then 3 else 0)
    else if i == 0 then -1 else if i == j.val then 1 else 0

def InIntegerSpan (blocks : Array Block) (v : List Int) : Prop :=
  ∃ w : Array Int, w.size = blocks.size ∧ productColumn (incidenceRows blocks) w = v

def check (rows : List (List Nat)) (n : Nat) (w : Fin 27 → Array Int) : Bool :=
  (List.finRange 27).all fun j =>
    decide ((w j).size = n ∧ productColumn rows (w j) = targetColumn j)

theorem check_sound (blocks : Array Block) (rows : List (List Nat))
    (w : Fin 27 → Array Int) (hr : incidenceRows blocks = rows)
    (hw : check rows blocks.size w = true) (j : Fin 27) :
    InIntegerSpan blocks (targetColumn j) := by
  apply Exists.intro (w j)
  rw [hr]
  exact of_decide_eq_true ((List.all_eq_true.mp hw) j (List.mem_finRange j))

#print axioms check_sound
end IncidenceSpanReflection
