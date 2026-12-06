import DegreeBudget
import LongDistance

namespace W402

open SimpleGraph

/-- An edge-minimal representative of the connected short-distance case inherits the smaller-order induction hypothesis. -/
abbrev DeletionDistanceCase (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V),
    G.Connected → G.dist a b = d → Fintype.card V ≤ 21 →
    (∀ v, 2 ≤ G.degree v) → (∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v) →
    G.degree a ≤ 2 → G.degree b ≤ 2 →
    (∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3) →
    (∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False) →
    (∀ (X : Type) [Fintype X] (F : SimpleGraph X) [DecidableRel F.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ F.degree z) → (∀ z ∉ D, 3 ≤ F.degree z) → Dyadic F) → Dyadic G

theorem suffice_eight_deletion_cases
    (d2 : DeletionDistanceCase 2) (d3 : DeletionDistanceCase 3) (d4 : DeletionDistanceCase 4)
    (d5 : DeletionDistanceCase 5) (d6 : DeletionDistanceCase 6) (d7 : DeletionDistanceCase 7)
    (d8 : DeletionDistanceCase 8) (d9 : DeletionDistanceCase 9)
    (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset V)
    (many : 3 ≤ Fintype.card V) (cap : Fintype.card V ≤ 21) (few : M.card ≤ 2)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v ∉ M, 3 ≤ G.degree v) : Dyadic G := by
  apply EdgeMinimal.suffice_independent_high_with_smaller 21 _ V G M many cap few floor ordinary
  intro X _ H _ a b conn ab apart atA atB _ hi rest near independent smaller
  have minimum (v : X) : 2 ≤ H.degree v := by
    by_cases va : v = a
    · subst v
      exact atA.ge
    by_cases vb : v = b
    · subst v
      exact atB.ge
    exact (by decide : 2 ≤ 3).trans (rest v va vb)
  by_cases distant : 10 ≤ H.dist a b
  · exact long_mark_distance H conn distant hi minimum rest
  have lower : 2 ≤ H.dist a b := (conn a b).one_lt_dist_of_ne_of_not_adj ab apart
  have choices : H.dist a b = 2 ∨ H.dist a b = 3 ∨ H.dist a b = 4 ∨ H.dist a b = 5 ∨
      H.dist a b = 6 ∨ H.dist a b = 7 ∨ H.dist a b = 8 ∨ H.dist a b = 9 := by omega
  rcases choices with h|h|h|h|h|h|h|h
  · exact d2 X H a b conn h hi minimum rest atA.le atB.le near independent smaller
  · exact d3 X H a b conn h hi minimum rest atA.le atB.le near independent smaller
  · exact d4 X H a b conn h hi minimum rest atA.le atB.le near independent smaller
  · exact d5 X H a b conn h hi minimum rest atA.le atB.le near independent smaller
  · exact d6 X H a b conn h hi minimum rest atA.le atB.le near independent smaller
  · exact d7 X H a b conn h hi minimum rest atA.le atB.le near independent smaller
  · exact d8 X H a b conn h hi minimum rest atA.le atB.le near independent smaller
  · exact d9 X H a b conn h hi minimum rest atA.le atB.le near independent smaller

#print axioms suffice_eight_deletion_cases

end W402
