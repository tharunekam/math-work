module

public import Init

public section

namespace Erdos552.CubicCycleBoundary

/-- Boundary labels are hubs 0 and 1 and the four associated singletons 2–5.
A six-bit row is an adjacency row on these six labels. -/
abbrev Row := Fin 64

def entry (r : Row) (b : Fin 6) : Bool := r.val / (2 ^ b.val) % 2 = 1

def hub (c : Fin 4) : Fin 6 := if c.val % 2 = 0 then 0 else 1

def single (c : Fin 4) : Fin 6 := ⟨c.val+2, by omega⟩

def mate (c : Fin 4) : Fin 4 :=
  if c = 0 then 1 else if c = 1 then 0 else if c = 2 then 3 else 2

def incident (b : Fin 6) (c : Fin 4) : Bool := b = hub c ∨ b = single c

def walks (w : Fin 6) (r : Row) (c : Fin 4) : Nat :=
  (incident w (mate c)).toNat + (entry r (hub c)).toNat + (entry r (single c)).toNat

/-- The six-cycle forced by the two-walk equations on the boundary.
The hubs see their own two singles. The cross-single edges are 2–5 and 3–4. -/
def cycleRow (b : Fin 6) : Row :=
  if b = 0 then 20 else if b = 1 then 40 else if b = 2 then 33
  else if b = 3 then 18 else if b = 4 then 9 else 6

private theorem hub_rows : ∀ (w : Fin 6) (r : Row), w.val < 2 →
    entry r w = false → (∀ c, walks w r c = 1) → r = cycleRow w := by
  decide

private theorem boundary_rows : ∀ (w : Fin 6) (r : Row),
    entry r w = false → (∀ c, walks w r c = 1) →
    (∀ h : Fin 6, h.val < 2 → entry r h = entry (cycleRow h) w) →
    r = cycleRow w := by
  decide

/-- In any simple symmetric six-vertex boundary with unique walks to each
of the four core vertices, the entire boundary is forced to be the specified C6. -/
theorem forced_boundary (rows : Fin 6 → Row)
    (loopless : ∀ w, entry (rows w) w = false)
    (symm : ∀ v w, entry (rows v) w = entry (rows w) v)
    (unique : ∀ w c, walks w (rows w) c = 1) : ∀ w, rows w = cycleRow w := by
  intro w
  apply boundary_rows w (rows w) (loopless w) (unique w)
  intro h hh
  rw [symm w h, hub_rows h (rows h) hh (loopless h) (unique h)]

/-- A vertex missing the core must be adjacent to both hubs, and only to
those hubs in the boundary. Two singles of the same parity already share
their hub, so C4-freeness excludes seeing both of them. -/
theorem forced_silent_row : ∀ (r : Row),
    (∀ c : Fin 4, (entry r (hub c)).toNat + (entry r (single c)).toNat = 1) →
    ¬ (entry r 2 = true ∧ entry r 4 = true) →
    ¬ (entry r 3 = true ∧ entry r 5 = true) → r = 3 := by
  decide

/-- The finite boundary rows and the ordinary C4-free codegree constraints
already force the number of additional vertices to be at most one. -/
theorem at_most_one_silent {m : Nat} (boundary : Fin 6 → Row) (extra : Fin m → Row)
    (loopless : ∀ w, entry (boundary w) w = false)
    (symm : ∀ v w, entry (boundary v) w = entry (boundary w) v)
    (uniqueBoundary : ∀ w c, walks w (boundary w) c = 1)
    (uniqueExtra : ∀ x c, (entry (extra x) (hub c)).toNat +
      (entry (extra x) (single c)).toNat = 1)
    (noBoundarySquare : ∀ (x : Fin m) (h a b : Fin 6), a ≠ b →
      entry (boundary h) a = true → entry (boundary h) b = true →
      entry (extra x) a = true → entry (extra x) b = true → False)
    (noExtraSquare : ∀ x y : Fin m, x ≠ y →
      entry (extra x) 0 = true → entry (extra x) 1 = true →
      entry (extra y) 0 = true → entry (extra y) 1 = true → False) :
    m ≤ 1 := by
  have shape := forced_boundary boundary loopless symm uniqueBoundary
  have rows (x : Fin m) : extra x = 3 := by
    apply forced_silent_row (extra x) (uniqueExtra x)
    · intro h
      apply noBoundarySquare x 0 2 4 (by decide) _ _ h.1 h.2 <;>
        rw [shape] <;> decide
    · intro h
      apply noBoundarySquare x 1 3 5 (by decide) _ _ h.1 h.2 <;>
        rw [shape] <;> decide
  by_cases hm : m ≤ 1
  · exact hm
  · exfalso
    let a : Fin m := ⟨0, by omega⟩
    let b : Fin m := ⟨1, by omega⟩
    have hab : a ≠ b := by
      intro h
      have hv := congrArg Fin.val h
      change 0 = 1 at hv
      omega
    apply noExtraSquare a b hab <;> rw [rows] <;> decide

/-- Adjacency of the eleven-vertex example. Restricting to the first ten
vertices gives the other possible host. Labels 0–3 are the leave cycle,
4–5 its hubs, 6–9 its singletons and 10 the optional vertex. -/
def exampleRow : Nat → Nat
  | 0 => 82
  | 1 => 161
  | 2 => 280
  | 3 => 548
  | 4 => 1349
  | 5 => 1674
  | 6 => 529
  | 7 => 290
  | 8 => 148
  | 9 => 104
  | 10 => 48
  | _ => 0

def edge (v w : Nat) : Bool := exampleRow v / (2 ^ w) % 2 = 1

def countUpTo (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => countUpTo p n + (p n).toNat

def common (n v w : Nat) : Nat :=
  countUpTo (fun z => edge v z && edge w z) n

abbrev IsCubicCycleHost (n : Nat) : Prop :=
  (∀ v : Fin n, edge v.val v.val = false) ∧
  (∀ v w : Fin n, edge v.val w.val = edge w.val v.val ∧
    (v ≠ w → common n v.val w.val ≤ 1)) ∧
  (∀ v : Fin n, v.val < 4 → countUpTo (edge v.val) n = 3 ∧
    ∀ w : Fin n, v ≠ w → (common n v.val w.val = 0 ↔
      w.val < 4 ∧ v.val % 2 ≠ w.val % 2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem both_orders_attained : IsCubicCycleHost 10 ∧ IsCubicCycleHost 11 := by
  decide

end Erdos552.CubicCycleBoundary

#print axioms Erdos552.CubicCycleBoundary.forced_boundary
#print axioms Erdos552.CubicCycleBoundary.forced_silent_row

#print axioms Erdos552.CubicCycleBoundary.at_most_one_silent
#print axioms Erdos552.CubicCycleBoundary.both_orders_attained
