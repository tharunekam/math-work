module
prelude
public import Init.Data.Array.Lemmas
public import Init.Data.List.Lemmas
public import Init.Data.Fin.Lemmas
public import Init.Data.Bool
public import Init.Data.Prod
public import Init.RCases
public import Init.Omega
public import Init.ByCases
public import StarTrie
public section

namespace Erdos132.StarRuleGeometry
open Erdos132.StarTrie

abbrev Base := Nat → Nat → Nat

/-- A fixed edge of the original root, or a spoke into the last vertex. -/
@[expose] def edge (base : Base) (last : Nat) (f : Nat → Nat) (i j : Nat) : Nat :=
  if max i j = last then f (min i j) else base (min i j) (max i j)

/-- A leaf certifies a spoke only by positively citing its assigned colour. -/
@[expose] def forces (base : Base) (last : Nat) (r : Rule) (i j colour : Nat) : Bool :=
  if max i j = last then decide ((min i j,colour) ∈ r)
  else decide (base (min i j) (max i j) = colour)

theorem forced (base : Base) (last : Nat) (r : Rule) (f : Nat → Nat)
    (agree : ∀ l ∈ r, f l.1 = l.2) (i j c : Nat)
    (h : forces base last r i j c = true) : edge base last f i j = c := by
  by_cases endpt : max i j = last
  · simp only [forces,endpt,if_true] at h
    simpa only [edge,endpt,if_true] using agree (min i j,c) (of_decide_eq_true h)
  · simpa only [edge,forces,endpt,if_false,decide_eq_true_eq] using h

theorem edge_comm (base : Base) (last : Nat) (f : Nat → Nat) (i j : Nat) :
    edge base last f i j = edge base last f j i := by
  simp only [edge,Nat.max_comm i j,Nat.min_comm i j]

/-- A finite certificate for every edge of a forbidden pattern, after injecting
both its sites and its colours into the larger table. -/
@[expose] def fits {m : Nat} (base : Base) (last : Nat) (r : Rule)
    (small : Fin m → Fin m → Nat) (site : Fin m → Nat) (colour : Nat → Nat) : Prop :=
  ∀ a b : Fin m, a < b → forces base last r (site a) (site b) (colour (small a b)) = true

theorem fits_edges {m : Nat} (base : Base) (last : Nat) (r : Rule) (f : Nat → Nat)
    (agree : ∀ l ∈ r, f l.1 = l.2) (small : Fin m → Fin m → Nat)
    (site : Fin m → Nat) (colour : Nat → Nat) (h : fits base last r small site colour)
    (a b : Fin m) (lt : a < b) :
    edge base last f (site a) (site b) = colour (small a b) :=
  forced base last r f agree _ _ _ (h a b lt)

/-- The first two positions are the poles of two circles. The other three
positions would be distinct common circle intersections. -/
@[expose] def circles (base : Base) (last : Nat) (r : Rule) (site : Fin 5 → Nat) (u v : Nat) : Prop :=
  ∀ k : Fin 3, forces base last r (site 0) (site ⟨k.val+2, by omega⟩) u = true ∧
                 forces base last r (site 1) (site ⟨k.val+2, by omega⟩) v = true

theorem circle_edges (base : Base) (last : Nat) (r : Rule) (f : Nat → Nat)
    (agree : ∀ l ∈ r, f l.1 = l.2) (site : Fin 5 → Nat) (u v : Nat)
    (h : circles base last r site u v) (k : Fin 3) :
    edge base last f (site 0) (site ⟨k.val+2, by omega⟩) = u ∧
    edge base last f (site 1) (site ⟨k.val+2, by omega⟩) = v :=
  ⟨forced base last r f agree _ _ _ (h k).1, forced base last r f agree _ _ _ (h k).2⟩

end Erdos132.StarRuleGeometry
#print axioms Erdos132.StarRuleGeometry.fits_edges
#print axioms Erdos132.StarRuleGeometry.circle_edges
