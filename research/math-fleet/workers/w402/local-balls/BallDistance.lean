import BallObstruction
import BallWitness
import TenSlotGraph

/-! The two marked vertices in a small square- and octagon-free graph are
at distance at most eight. No independence of the high vertices is assumed. -/
namespace W402.BallDistance
open SimpleGraph W402.BallLabels

theorem far_forces_short_cycle {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (connected : G.Connected) (a b : V)
    (cap : Fintype.card V ≤ 21) (far : 9 ≤ G.dist a b)
    (atA : G.degree a = 2) (atB : G.degree b = 2)
    (ordinary : ∀ x, x ≠ a → x ≠ b → 3 ≤ G.degree x)
    (near : ∀ w, G.Adj a w ∨ G.Adj b w → G.degree w = 3) :
    cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G := by
  by_cases square : cycleGraph 4 ⊑ G
  · exact Or.inl square
  by_cases eight : cycleGraph 8 ⊑ G
  · exact Or.inr eight
  have forbidden (n : Nat) (casesN : n = 4 ∨ n = 8) : ¬ cycleGraph n ⊑ G := by
    rcases casesN with rfl | rfl
    · exact square
    · exact eight
  have unique (x y v w : V) (xy : x ≠ y) (xv : G.Adj x v) (yv : G.Adj y v)
      (xw : G.Adj x w) (yw : G.Adj y w) : v = w := by
    apply Classical.byContradiction
    exact fun vw => square (BallWitness.square_of_four xv yv.symm yw xw.symm xy vw)
  have big (root other : V) (distance : 9 ≤ G.dist root other) (degree : G.degree root = 2)
      (neighbors : ∀ w, G.Adj root w → G.degree w = 3)
      (rest : ∀ x, x ≠ root → x ≠ other → 3 ≤ G.degree x) :
      11 ≤ (RootBalls.vertices G root 4).card := by
    apply BallObstruction.radius_four G connected root degree neighbors _ unique forbidden
      (BallWitness.cycle_of_ring G) (fun _ e model => no_ten_slot_model e model)
    intro v notRoot inside
    apply rest v notRoot
    rintro rfl
    omega
  have left := big a b far atA (fun w edge => near w (Or.inl edge)) ordinary
  have reversed : G.dist b a = G.dist a b := SimpleGraph.dist_comm
  have right := big b a (by rw [reversed]; exact far)
    atB (fun w edge => near w (Or.inr edge)) (fun x xb xa => ordinary x xa xb)
  have contradiction := RootBalls.dist_le_eight connected cap left right
  omega

end W402.BallDistance
#print axioms W402.BallDistance.far_forces_short_cycle
