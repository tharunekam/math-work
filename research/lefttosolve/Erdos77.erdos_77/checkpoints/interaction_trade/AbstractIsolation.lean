import Init

namespace Erdos77AbstractIsolation

/-- One original row, with distinct variables for its four guard columns. -/
structure Row (J : Type) where
  diagonal : Bool
  off : J → Bool
  y : Bool
  z : Bool
  t : Bool
  s : Bool

def hits {J : Type} (row : Row J) : Prop :=
  (∀ j, row.diagonal = true ∨ row.off j = true) ∧
  (row.y = true ∨ row.t = true) ∧ (row.z = true ∨ row.s = true)

def safe {J : Type} (row : Row J) : Prop :=
  row.diagonal = false ∧ (∀ j, row.off j = false ∨ row.y = false) ∧
  (row.y = false ∨ row.s = false) ∧ (row.z = false ∨ row.t = false)

def keep (J : Type) : Row J := ⟨false, fun _ => true, false, false, true, true⟩

def repair (J : Type) : Row J := ⟨true, fun _ => false, false, false, true, true⟩

theorem keep_hits_and_safe (J : Type) : hits (keep J) ∧ safe (keep J) := by
  simp [hits, safe, keep]

theorem repair_hits_and_unsafe (J : Type) : hits (repair J) ∧ ¬ safe (repair J) := by
  simp [hits, safe, repair]

/-- A nonempty off-diagonal row leaves just one good hitting pattern. -/
theorem unique_good {J : Type} (j₀ : J) (row : Row J)
    (hr : hits row) (hb : safe row) : row = keep J := by
  obtain ⟨d, off, y, z, t, s⟩ := row
  obtain ⟨hdo, hyt, hzs⟩ := hr
  obtain ⟨hd, hoy, _, hzt⟩ := hb
  change d = false at hd
  subst d
  have hoff : ∀ j, off j = true := fun j => (hdo j).resolve_left (by change false ≠ true; decide)
  have hy : y = false := (hoy j₀).resolve_left (by simp [hoff j₀])
  subst y
  have ht : t = true := hyt.resolve_left (by change false ≠ true; decide)
  subst t
  have hz : z = false := hzt.resolve_right (by change true ≠ false; decide)
  subst z
  have hs : s = true := hzs.resolve_left (by change false ≠ true; decide)
  subst s
  have hoff' : off = fun _ => true := funext hoff
  subst off
  rfl

structure Prices (J : Type) where
  diagonal : Int
  off : J → Int
  y : Int
  z : Int
  t : Int
  s : Int

def offCost {J : Type} (w : J → Int) (selected : J → Bool) : List J → Int
  | [] => 0
  | j :: rest => (if selected j then w j else 0) + offCost w selected rest

private theorem offCost_false {J : Type} (w : J → Int) (columns : List J) :
    offCost w (fun _ => false) columns = 0 := by
  induction columns with
  | nil => rfl
  | cons j rest ih => simp [offCost, ih]

def rowCost {J : Type} (columns : List J) (p : Prices J) (r : Row J) : Int :=
  (if r.diagonal then p.diagonal else 0) + offCost p.off r.off columns +
  (if r.y then p.y else 0) + (if r.z then p.z else 0) +
  (if r.t then p.t else 0) + (if r.s then p.s else 0)

/-- Holding the other rows fixed, a strictly cheapest good hitter forces the
original diagonal pair to cost more than all of the original off-diagonal pairs. -/
theorem row_dominance {J : Type} (columns : List J) (p : Prices J)
    (otherRowsCost : Int)
    (isolates : ∀ r : Row J, hits r → ¬ safe r →
      otherRowsCost + rowCost columns p (keep J) < otherRowsCost + rowCost columns p r) :
    offCost p.off (fun _ => true) columns < p.diagonal := by
  obtain ⟨hr, hb⟩ := repair_hits_and_unsafe J
  have cheaper := isolates (repair J) hr hb
  simp [rowCost, keep, repair, offCost_false] at cheaper
  omega

end Erdos77AbstractIsolation

#print axioms Erdos77AbstractIsolation.keep_hits_and_safe
#print axioms Erdos77AbstractIsolation.repair_hits_and_unsafe
#print axioms Erdos77AbstractIsolation.unique_good
#print axioms Erdos77AbstractIsolation.row_dominance
