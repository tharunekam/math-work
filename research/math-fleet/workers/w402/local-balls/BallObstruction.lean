import BallSeedRows
import BallPositive
import BallRing

/-! A complete transfer from a physical radius-four ball into its ten-slot
finite table. The independent finite refutation can be joined at one clause. -/
namespace W402.BallObstruction
open SimpleGraph W402.BallNames W402.BallNamedRows W402.BallLabels

theorem radius_four {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (connected : G.Connected) (root : V) (two : G.degree root = 2)
    (three : ∀ x, G.Adj root x → G.degree x = 3)
    (ordinary : ∀ v, v ≠ root → G.dist root v < 4 → 3 ≤ G.degree v)
    (unique : ∀ x y v w, x ≠ y → G.Adj x v → G.Adj y v → G.Adj x w → G.Adj y w → v = w)
    (forbidden : ∀ n : Nat, n = 4 ∨ n = 8 → ¬ cycleGraph n ⊑ G)
    (cycle_intro : ∀ l : List V, 3 ≤ l.length → l.Nodup → l.IsChain G.Adj →
      (∀ ne : l ≠ [], G.Adj (l.getLast ne) (l.head ne)) → cycleGraph l.length ⊑ G)
    (refute : ∀ (t : Bool) (e : Nat → Nat → Bool), Table t e → False) :
    11 ≤ (RootBalls.vertices G root 4).card := by
  apply Nat.le_of_not_lt
  intro small
  let ball := RootBalls.vertices G root 4
  have cap : ball.card ≤ 10 := by change (RootBalls.vertices G root 4).card ≤ 10; omega
  have finish (t : Bool) (prefixNames : List V) (distinct : prefixNames.Nodup)
      (inside : ∀ v ∈ prefixNames, v ∈ ball)
      (rootFirst : ∀ tail : List V, (prefixNames ++ tail)[0]? = some root)
      (fixedRows : ∀ tail : List V, (prefixNames ++ tail).Nodup → FixedRows G (prefixNames ++ tail) t) :
      False := by
    let names := complete prefixNames ball
    have nd : names.Nodup := nodup_complete prefixNames ball distinct
    have narrow : names.length ≤ 10 := (length_complete prefixNames ball distinct inside).trans_le cap
    have fixed : FixedRows G names t := fixedRows _ nd
    have first : names[0]? = some root := rootFirst _
    have covered (v : V) (near : G.dist root v < 4) (w : V) (edge : G.Adj v w) : w ∈ names :=
      BallDegrees.interior_covered G connected root v 4 prefixNames inside near w edge
    apply refute t (indexed G names)
    refine ⟨indexed_symmetric G names,?_,?_,?_,?_⟩
    · intro x y hx hy _ early
      exact fixed_to_stem G names fixed x y hx hy early
    · exact BallPositive.front_degree G connected root names nd narrow fixed first ordinary covered
    · exact BallPositive.outer_degree G connected root names nd narrow fixed first ordinary covered
    · exact BallRing.missing G names nd root forbidden cycle_intro
  rcases BallStem.classify G root two three unique with triangular | opened
  · obtain ⟨s⟩ := triangular
    apply finish true [root,s.x,s.y,s.u,s.v] s.distinct ?_ (fun _ => rfl) (BallSeedRows.triangle_fixed G root s)
    have edge0 : G.Adj root s.x := (G.mem_neighborFinset _ _).mp (by simp [s.rootNeighbors])
    have edge1 : G.Adj root s.y := (G.mem_neighborFinset _ _).mp (by simp [s.rootNeighbors])
    have edge2 : G.Adj s.x s.u := (G.mem_neighborFinset _ _).mp (by simp [s.leftNeighbors])
    have edge3 : G.Adj s.y s.v := (G.mem_neighborFinset _ _).mp (by simp [s.rightNeighbors])
    intro v member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact RootBalls.mem_vertices.mpr (by simp)
    · exact RootBalls.neighbor_inside connected (by simp : G.dist root root < 4) edge0
    · exact RootBalls.neighbor_inside connected (by simp : G.dist root root < 4) edge1
    · exact RootBalls.neighbor_inside connected
        (by rw [SimpleGraph.dist_eq_one_iff_adj.mpr edge0]; decide) edge2
    · exact RootBalls.neighbor_inside connected
        (by rw [SimpleGraph.dist_eq_one_iff_adj.mpr edge1]; decide) edge3
  · obtain ⟨s⟩ := opened
    apply finish false [root,s.x,s.y,s.u,s.v,s.w,s.z] s.distinct ?_ (fun _ => rfl) (BallSeedRows.open_fixed G root s)
    have edge0 : G.Adj root s.x := (G.mem_neighborFinset _ _).mp (by simp [s.rootNeighbors])
    have edge1 : G.Adj root s.y := (G.mem_neighborFinset _ _).mp (by simp [s.rootNeighbors])
    have edge2 : G.Adj s.x s.u := (G.mem_neighborFinset _ _).mp (by simp [s.leftNeighbors])
    have edge3 : G.Adj s.x s.v := (G.mem_neighborFinset _ _).mp (by simp [s.leftNeighbors])
    have edge4 : G.Adj s.y s.w := (G.mem_neighborFinset _ _).mp (by simp [s.rightNeighbors])
    have edge5 : G.Adj s.y s.z := (G.mem_neighborFinset _ _).mp (by simp [s.rightNeighbors])
    intro v member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact RootBalls.mem_vertices.mpr (by simp)
    · exact RootBalls.neighbor_inside connected (by simp : G.dist root root < 4) edge0
    · exact RootBalls.neighbor_inside connected (by simp : G.dist root root < 4) edge1
    · exact RootBalls.neighbor_inside connected
        (by rw [SimpleGraph.dist_eq_one_iff_adj.mpr edge0]; decide) edge2
    · exact RootBalls.neighbor_inside connected
        (by rw [SimpleGraph.dist_eq_one_iff_adj.mpr edge0]; decide) edge3
    · exact RootBalls.neighbor_inside connected
        (by rw [SimpleGraph.dist_eq_one_iff_adj.mpr edge1]; decide) edge4
    · exact RootBalls.neighbor_inside connected
        (by rw [SimpleGraph.dist_eq_one_iff_adj.mpr edge1]; decide) edge5

end W402.BallObstruction
#print axioms W402.BallObstruction.radius_four
