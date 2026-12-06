import DegreeBudget
import DistanceBound
import GrowthOrder16Distance2
import GrowthOrder16Distance3
import GrowthOrder16Distance4
import GrowthOrder16Distance5
import GrowthOrder16Distance6
import GrowthOrder16Distance7
import GrowthOrder16Distance8
import GrowthOrder16Distance9

namespace W402.GrowthOrder16

open SimpleGraph

theorem bounded_two_defects :
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (M : Finset W),
    3 ≤ Fintype.card W → Fintype.card W ≤ 16 → M.card ≤ 2 →
    (∀ w, 2 ≤ H.degree w) → (∀ w ∉ M, 3 ≤ H.degree w) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ H := by
  intro W _ H _ M many cap few floor ordinary
  apply W402.EdgeMinimal.suffice_independent_high_with_smaller 16 _ W H M many cap few floor ordinary
  intro X _ H _ a b conn ab apart atA atB lo hi rest near apartHigh smaller
  have minimum (v : X) : 2 ≤ H.degree v := by
    by_cases va : v = a
    · subst v
      exact atA.ge
    by_cases vb : v = b
    · subst v
      exact atB.ge
    exact (by decide : 2 ≤ 3).trans (rest v va vb)
  by_cases distant : 10 ≤ H.dist a b
  · by_cases square : cycleGraph 4 ⊑ H
    · exact ⟨2, by decide, square⟩
    obtain ⟨p, _, geodesic⟩ := conn.exists_path_of_dist a b
    have count := W402.order_of_marked_distance H (W402.uniqueCommon_of_no_square square) p geodesic minimum rest
    omega
  have lower : 2 ≤ H.dist a b := (conn a b).one_lt_dist_of_ne_of_not_adj ab apart
  have choices : H.dist a b = 2 ∨ H.dist a b = 3 ∨ H.dist a b = 4 ∨ H.dist a b = 5 ∨
      H.dist a b = 6 ∨ H.dist a b = 7 ∨ H.dist a b = 8 ∨ H.dist a b = 9 := by omega
  rcases choices with h|h|h|h|h|h|h|h
  · exact Erdos64BoundedCycles.GrowthOrder16Distance2.complete H conn h hi minimum rest atA.le atB.le near apartHigh smaller
  · exact Erdos64BoundedCycles.GrowthOrder16Distance3.complete H conn h hi minimum rest atA.le atB.le near apartHigh smaller
  · exact Erdos64BoundedCycles.GrowthOrder16Distance4.complete H conn h hi minimum rest atA.le atB.le near apartHigh smaller
  · exact Erdos64BoundedCycles.GrowthOrder16Distance5.complete H conn h hi minimum rest atA.le atB.le near apartHigh smaller
  · exact Erdos64BoundedCycles.GrowthOrder16Distance6.complete H conn h hi minimum rest atA.le atB.le near apartHigh smaller
  · exact Erdos64BoundedCycles.GrowthOrder16Distance7.complete H conn h hi minimum rest atA.le atB.le near apartHigh smaller
  · exact Erdos64BoundedCycles.GrowthOrder16Distance8.complete H conn h hi minimum rest atA.le atB.le near apartHigh smaller
  · exact Erdos64BoundedCycles.GrowthOrder16Distance9.complete H conn h hi minimum rest atA.le atB.le near apartHigh smaller

#print axioms bounded_two_defects

end W402.GrowthOrder16
