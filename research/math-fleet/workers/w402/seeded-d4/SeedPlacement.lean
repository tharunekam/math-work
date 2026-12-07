import ConcreteMemo
import Mathlib.Data.List.Nodup

/-! Realize a finite positive marked diagram as the initial board of the graph search. -/
namespace W402.Seeded
open W402.GrowthProgram W402.ConcreteMemo
open SimpleGraph

private theorem first_two {V : Type*} {a b : V} {xs : List V}
    (marks : xs.take 2 = [a, b]) :
    (xs[0]?).getD a = a ∧ (xs[1]?).getD a = b := by
  cases xs with
  | nil => simp at marks
  | cons x tail =>
    cases tail with
    | nil => simp at marks
    | cons y rest =>
      have pair : [x, y] = [a, b] := marks
      exact ⟨(List.cons.inj pair).1, (List.cons.inj (List.cons.inj pair).2).1⟩

theorem placement_of_list {V : Type*} {G : SimpleGraph V} {a b : V}
    (root : Board) (edges : List (Nat × Nat)) (large : 2 ≤ root.size)
    (small : root.size ≤ 21)
    (cover : ∀ i j : Fin 22, adjacent root i.val j.val = true →
      i.val < root.size ∧ j.val < root.size ∧
        ((i.val, j.val) ∈ edges ∨ (j.val, i.val) ∈ edges))
    (xs : List V) (length : xs.length = root.size) (distinct : xs.Nodup)
    (marks : xs.take 2 = [a, b])
    (positive : ∀ e ∈ edges, G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) :
    Nonempty (Placement G.Adj a b root) := by
  obtain ⟨first, second⟩ := first_two marks
  refine ⟨{ name := fun i => (xs[i]?).getD a
            first := first
            second := second
            large := large
            small := small
            injective := ?_
            holds := ?_ }⟩
  · intro i j hi hj equal
    have li : i < xs.length := by omega
    have lj : j < xs.length := by omega
    change (xs[i]?).getD a = (xs[j]?).getD a at equal
    rw [List.getElem?_eq_getElem li, List.getElem?_eq_getElem lj] at equal
    have entry : xs.get ⟨i, li⟩ = xs.get ⟨j, lj⟩ := equal
    exact congrArg Fin.val (distinct.injective_get entry)
  · intro i j hi hj edge
    obtain ⟨inside, within, forward | reverse⟩ := cover ⟨i, hi⟩ ⟨j, hj⟩ edge
    · exact ⟨inside, within, positive (i, j) forward⟩
    · exact ⟨inside, within, (positive (j, i) reverse).symm⟩

end W402.Seeded

#print axioms W402.Seeded.placement_of_list
