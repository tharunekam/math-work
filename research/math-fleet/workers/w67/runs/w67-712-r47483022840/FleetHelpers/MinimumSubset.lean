import Std

namespace FleetHelpers.MinimumSubset

abbrev Edge (α : Type) := α × α × α

def one (p : α → Bool) (e : Edge α) : Nat :=
  (if p e.1 then 1 else 0) + (if p e.2.1 then 1 else 0) + (if p e.2.2 then 1 else 0)

def two (p : α → Bool) (e : Edge α) : Nat :=
  (if p e.1 && p e.2.1 then 1 else 0) + (if p e.1 && p e.2.2 then 1 else 0) +
  (if p e.2.1 && p e.2.2 then 1 else 0)

def inside (p : α → Bool) (e : Edge α) : Nat :=
  if p e.1 && p e.2.1 && p e.2.2 then 1 else 0

def outside (p : α → Bool) (e : Edge α) : Nat :=
  if p e.1 || p e.2.1 || p e.2.2 then 0 else 1

abbrev total (f : Edge α → Nat) (es : List (Edge α)) := (es.map f).sum

theorem edge_sieve (p : α → Bool) (e : Edge α) :
    outside p e + one p e + inside p e = 1 + two p e := by
  cases a : p e.1 <;> cases b : p e.2.1 <;> cases c : p e.2.2 <;>
    simp [one,two,inside,outside,a,b,c]

/-- Inclusion-exclusion for vertex deletion, summed over actual triples. -/
theorem deletion_sieve (p : α → Bool) (es : List (Edge α)) :
    total (outside p) es + total (one p) es + total (inside p) es =
      es.length + total (two p) es := by
  induction es with
  | nil => rfl
  | cons e tail ih =>
    have h := edge_sieve p e
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-- For a set of degree-90 vertices, `d` is the sum of 10 minus each
internal pair codegree. Both double-counting inputs use unordered pairs. -/
theorem order19_balance (p : α → Bool) (es : List (Edge α)) (s d : Nat)
    (sz : es.length = 574) (degrees : total (one p) es = 90*s)
    (pairs : total (two p) es + d = 10 * (s*(s-1)/2)) :
    total (outside p) es + 90*s + total (inside p) es + d =
      574 + 10 * (s*(s-1)/2) := by
  have h := deletion_sieve p es
  omega

/-- Specialized consequences use `inner` for induced triples and `d` for
the sum of the pair deficits. -/
theorem cut_three (outer inner d : Nat)
    (h : outer + 90*3 + inner + d = 574 + 10*(3*(3-1)/2)) : outer ≤ 334 := by omega

theorem cut_four (outer inner d : Nat)
    (h : outer + 90*4 + inner + d = 574 + 10*(4*(4-1)/2)) : outer ≤ 274 := by omega

theorem cut_five (outer inner d : Nat) (cap : outer ≤ 220)
    (h : outer + 90*5 + inner + d = 574 + 10*(5*(5-1)/2)) : 4 ≤ inner + d := by omega

theorem cut_six (outer inner d : Nat) (cap : outer ≤ 174)
    (h : outer + 90*6 + inner + d = 574 + 10*(6*(6-1)/2)) : 10 ≤ inner + d := by omega

theorem cut_seven (outer inner d : Nat) (cap : outer ≤ 136)
    (h : outer + 90*7 + inner + d = 574 + 10*(7*(7-1)/2)) : 18 ≤ inner + d := by omega

theorem eighteen_minimum_deficit (d : Nat)
    (h : 0 + 90*18 + 472 + d = 574 + 10*(18*(18-1)/2)) : d = 12 := by omega

end FleetHelpers.MinimumSubset

#print axioms FleetHelpers.MinimumSubset.deletion_sieve
#print axioms FleetHelpers.MinimumSubset.order19_balance
