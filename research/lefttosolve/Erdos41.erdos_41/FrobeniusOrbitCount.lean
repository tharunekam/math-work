module

prelude
public import Init

@[expose] public section
namespace Erdos41.FrobeniusSpan

/-- Membership of the three cyclically ordered elements of a nonzero orbit. -/
abbrev Orbit := Bool × Bool × Bool

def bit : Bool → Nat
  | false => 0
  | true => 1

def occupancy (v : Orbit) : Nat := bit v.1 + bit v.2.1 + bit v.2.2

def overlap (v : Orbit) : Nat :=
  bit (v.1 && v.2.1) + bit (v.2.1 && v.2.2) + bit (v.2.2 && v.1)

private theorem one_orbit (v : Orbit) : occupancy v ≤ 1 + overlap v := by
  obtain ⟨a,b,c⟩ := v
  cases a <;> cases b <;> cases c <;> decide

theorem sum_orbits (rows : List Orbit) :
    (rows.map occupancy).sum ≤ rows.length + (rows.map overlap).sum := by
  induction rows with
  | nil => decide
  | cons v tail ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h := one_orbit v
    omega

/-- With at most one overlap under the order-three map, at most one third
of the nonzero field elements plus one point can be selected. -/
theorem retention_bound (hasZero : Bool) (rows : List Orbit)
    (h : bit hasZero + (rows.map overlap).sum ≤ 1) :
    3*(bit hasZero + (rows.map occupancy).sum) ≤ (3*rows.length+1)+2 := by
  have bound := sum_orbits rows
  omega

end Erdos41.FrobeniusSpan
#print axioms Erdos41.FrobeniusSpan.retention_bound
