import BoundedMinimal
import LongDistance

namespace W402

open SimpleGraph

/-- The unresolved distance interval after reducing the number of defects
and excluding every connected marked distance of at least ten. -/
abbrev BoundedShortDistanceCase (bound d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = d → Fintype.card V ≤ bound →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) → Dyadic G

theorem suffice_eight_distances_bounded (bound : ℕ) (within : bound ≤ 21)
    (d2 : BoundedShortDistanceCase bound 2) (d3 : BoundedShortDistanceCase bound 3) (d4 : BoundedShortDistanceCase bound 4)
    (d5 : BoundedShortDistanceCase bound 5) (d6 : BoundedShortDistanceCase bound 6) (d7 : BoundedShortDistanceCase bound 7)
    (d8 : BoundedShortDistanceCase bound 8) (d9 : BoundedShortDistanceCase bound 9)
    (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ bound) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) : Dyadic G := by
  apply suffice_two_nonadjacent_bounded bound _ V G M many cap few floor ordinary
  intro X _ H _ a b conn ab apart atA atB lo hi rest near
  have minimum (v : X) : 2 ≤ H.degree v := by
    by_cases va : v = a
    · subst v
      exact atA.ge
    by_cases vb : v = b
    · subst v
      exact atB.ge
    exact (by decide : 2 ≤ 3).trans (rest v va vb)
  by_cases distant : 10 ≤ H.dist a b
  · exact long_mark_distance H conn distant (hi.trans within) minimum rest
  have lower : 2 ≤ H.dist a b := (conn a b).one_lt_dist_of_ne_of_not_adj ab apart
  have choices : H.dist a b = 2 ∨ H.dist a b = 3 ∨ H.dist a b = 4 ∨ H.dist a b = 5 ∨
      H.dist a b = 6 ∨ H.dist a b = 7 ∨ H.dist a b = 8 ∨ H.dist a b = 9 := by omega
  rcases choices with h|h|h|h|h|h|h|h
  · exact d2 X H a b conn h hi minimum rest atA.le atB.le near
  · exact d3 X H a b conn h hi minimum rest atA.le atB.le near
  · exact d4 X H a b conn h hi minimum rest atA.le atB.le near
  · exact d5 X H a b conn h hi minimum rest atA.le atB.le near
  · exact d6 X H a b conn h hi minimum rest atA.le atB.le near
  · exact d7 X H a b conn h hi minimum rest atA.le atB.le near
  · exact d8 X H a b conn h hi minimum rest atA.le atB.le near
  · exact d9 X H a b conn h hi minimum rest atA.le atB.le near

end W402
