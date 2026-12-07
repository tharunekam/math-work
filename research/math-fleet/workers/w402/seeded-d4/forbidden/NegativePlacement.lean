import SeedPlacement
import NegativeCheck

/-! The negative diagram in this registered distance-four leaf is tested on the
actual marked vertices. Every graph placement at a positive test realizes that diagram. -/
namespace W402.Seeded.Negative2467
open W402.GrowthProgram W402.MemoProof
open SimpleGraph

def Occurs {V : Type*} (G : SimpleGraph V) (a b : V) : Prop :=
  ∃ xs : List V, xs.length = 13 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧
    ∀ e ∈ edges, G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)

theorem occurs_of_contains {V : Type*} {G : SimpleGraph V} {a b : V} {board : Board}
    (placement : Placement G.Adj a b board) (checked : contains board = true) : Occurs G a b := by
  obtain ⟨sizeCheck, allEdges⟩ := Bool.and_eq_true_iff.mp checked
  have size : 13 ≤ board.size := of_decide_eq_true sizeCheck
  let xs := (List.range 13).map placement.name
  have length : xs.length = 13 := by simp [xs]
  have distinct : xs.Nodup :=
    (List.nodup_range 13).map_on (fun i hi j hj eq => placement.injective i j
      (Nat.lt_of_lt_of_le (List.mem_range.mp hi) size) (Nat.lt_of_lt_of_le (List.mem_range.mp hj) size) eq)
  have marks : xs.take 2 = [a,b] := by
    change [placement.name 0, placement.name 1] = [a,b]
    rw [placement.first, placement.second]
  have value (i : Nat) (hi : i < 13) : (xs[i]?).getD a = placement.name i := by
    simp [xs, List.getElem?_range hi]
  refine ⟨xs, length, distinct, marks, ?_⟩
  intro e member
  have finiteCheck : edges.all (fun p => decide (p.1 < 13 ∧ p.2 < 13)) = true := by decide
  obtain ⟨left, right⟩ := of_decide_eq_true (List.all_eq_true.mp finiteCheck e member)
  rw [value e.1 left, value e.2 right]
  exact (placement.holds e.1 e.2 (by omega) (by omega) (List.all_eq_true.mp allEdges e member)).2.2

end W402.Seeded.Negative2467

#print axioms W402.Seeded.Negative2467.occurs_of_contains
