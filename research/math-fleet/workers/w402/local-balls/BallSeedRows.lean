import BallStem
import BallNamedRows

/-! Fix each of the three marked rows from actual graph neighborhoods.
Additional names may follow the stem, including every remaining vertex of the ball. -/
namespace W402.BallSeedRows
open SimpleGraph W402.BallRows W402.BallNamedRows

private theorem row_mem_lt (t : Bool) (i : Fin 3) {j : Nat} (h : j ∈ row t i.val) :
    j < (if t then 5 else 7) := by
  obtain ⟨i,hi⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  cases t <;> rcases choices with rfl | rfl | rfl <;> simp [row] at h ⊢ <;> omega

theorem triangle_fixed {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (root : V) (s : BallStem.TriangleStem G root) (tail : List V)
    (distinct : ([root,s.x,s.y,s.u,s.v] ++ tail).Nodup) :
    FixedRows G ([root,s.x,s.y,s.u,s.v] ++ tail) true := by
  let names := [root,s.x,s.y,s.u,s.v] ++ tail
  have present (i : Fin 3) (j : Nat) (member : j ∈ row true i.val) : j < names.length := by
    have inside := row_mem_lt true i member
    have room : 5 ≤ names.length := by simp [names]
    exact Nat.lt_of_lt_of_le inside room
  intro ⟨i,hi⟩ j
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases casesI with rfl | rfl | rfl
  · apply row_iff G names distinct (row true 0) (present 0) 0 root (by rfl) ?_ j
    simpa [images,row,names] using s.rootNeighbors
  · apply row_iff G names distinct (row true 1) (present 1) 1 s.x (by rfl) ?_ j
    simpa [images,row,names] using s.leftNeighbors
  · apply row_iff G names distinct (row true 2) (present 2) 2 s.y (by rfl) ?_ j
    simpa [images,row,names] using s.rightNeighbors

theorem open_fixed {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (root : V) (s : BallStem.OpenStem G root) (tail : List V)
    (distinct : ([root,s.x,s.y,s.u,s.v,s.w,s.z] ++ tail).Nodup) :
    FixedRows G ([root,s.x,s.y,s.u,s.v,s.w,s.z] ++ tail) false := by
  let names := [root,s.x,s.y,s.u,s.v,s.w,s.z] ++ tail
  have present (i : Fin 3) (j : Nat) (member : j ∈ row false i.val) : j < names.length := by
    have inside := row_mem_lt false i member
    have room : 7 ≤ names.length := by simp [names]
    exact Nat.lt_of_lt_of_le inside room
  intro ⟨i,hi⟩ j
  have casesI : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases casesI with rfl | rfl | rfl
  · apply row_iff G names distinct (row false 0) (present 0) 0 root (by rfl) ?_ j
    simpa [images,row,names] using s.rootNeighbors
  · apply row_iff G names distinct (row false 1) (present 1) 1 s.x (by rfl) ?_ j
    simpa [images,row,names] using s.leftNeighbors
  · apply row_iff G names distinct (row false 2) (present 2) 2 s.y (by rfl) ?_ j
    simpa [images,row,names] using s.rightNeighbors

end W402.BallSeedRows
#print axioms W402.BallSeedRows.triangle_fixed
#print axioms W402.BallSeedRows.open_fixed
