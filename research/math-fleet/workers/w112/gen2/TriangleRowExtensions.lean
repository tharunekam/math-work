import Mathlib

/-! Direct finite checks on the four exceptional edge–triangle squares. -/
namespace W112.TriangleRowExtensions

def edgeCount (triangles : List ℕ) (edge : ℕ) : ℕ :=
  (triangles.filter (fun t => (t &&& edge) == edge)).length

def covered (rows triangles : List ℕ) : Prop :=
  ∀ i j : Fin 8, i < j →
    let edge := 2 ^ (i : ℕ) + 2 ^ (j : ℕ)
    edge ∉ rows → edgeCount triangles edge ≤ 1

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

theorem board_1 : covered [20, 24, 34, 40, 65, 72, 80, 96, 129, 130, 132, 160]
    [88, 162, 73, 56, 84, 148, 97, 193, 98, 168, 131, 164] := by
  unfold covered
  decide

theorem board_2 : covered [12, 18, 33, 48, 68, 72, 80, 96, 129, 130, 136, 160]
    [76, 161, 140, 50, 82, 146, 49, 100, 88, 224, 131, 168] := by
  unfold covered
  decide

theorem board_3 : covered [20, 24, 34, 40, 65, 68, 72, 96, 129, 130, 132, 144]
    [104, 148, 84, 56, 98, 162, 152, 73, 100, 193, 134, 145] := by
  unfold covered
  decide

theorem board_4 : covered [24, 34, 36, 48, 65, 68, 72, 96, 129, 130, 136, 144]
    [100, 152, 56, 88, 52, 98, 162, 76, 97, 193, 138, 145] := by
  unfold covered
  decide

end W112.TriangleRowExtensions
