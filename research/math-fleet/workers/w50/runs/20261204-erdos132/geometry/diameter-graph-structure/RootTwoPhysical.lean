import RootTwoGraph
import DiameterPhysicalGraph

namespace Erdos132.DiameterGraph
open Erdos132.PlanarGram

/-- Squared distances of two equal diagonals and the four equal sides of their square. -/
def SquareDistances (S : Set Plane) (D d : ℝ) : Prop :=
  D^2 = 2*d^2 ∧ ∃ a b c e : S, sqDist a b=D^2 ∧ sqDist c e=D^2 ∧
    sqDist a c=d^2 ∧ sqDist a e=d^2 ∧ sqDist b c=d^2 ∧ sqDist b e=d^2

private theorem short_missing {S : Set Plane} {D d : ℝ} (Dpos : 0<D)
    (levels : ∀ a b : S, sqDist a b=D^2 ∨ sqDist a b≤d^2)
    {a b : S} (missing : ¬(maximumGraph S D).Adj a b) : sqDist a b≤d^2 := by
  rcases levels a b with exactLength|short
  · exfalso
    apply missing
    refine ⟨?_,exactLength⟩
    rintro rfl
    have zero : sqDist (a : Plane) a=0 := by simp [sqDist]
    linarith only [zero,exactLength,sq_pos_of_pos Dpos]
  · exact short

/-- At the closed square-root-two threshold every missing cross gives four exact
equal sides, and the distance ratio is exactly square-root two. -/
theorem cross_or_square (S : Set Plane) {D d : ℝ} (Dpos : 0<D) (gap : 2*d^2≤D^2)
    (levels : ∀ a b : S, sqDist a b=D^2 ∨ sqDist a b≤d^2) :
    OneCross (maximumGraph S D) ∨ SquareDistances S D d := by
  classical
  by_cases cross : OneCross (maximumGraph S D)
  · exact Or.inl cross
  right
  unfold OneCross at cross
  push_neg at cross
  obtain ⟨a,b,c,e,ab,ce,ac,ae,bc,be⟩ := cross
  have sum := cross_square_sum_lower a b c e
  rw [ab.2,ce.2] at sum
  have acBound := short_missing Dpos levels ac
  have aeBound := short_missing Dpos levels ae
  have bcBound := short_missing Dpos levels bc
  have beBound := short_missing Dpos levels be
  exact ⟨by linarith only [gap,sum,acBound,aeBound,bcBound,beBound],
    a,b,c,e,ab.2,ce.2,
    by linarith only [gap,sum,acBound,aeBound,bcBound,beBound],
    by linarith only [gap,sum,acBound,aeBound,bcBound,beBound],
    by linarith only [gap,sum,acBound,aeBound,bcBound,beBound],
    by linarith only [gap,sum,acBound,aeBound,bcBound,beBound]⟩

/-- Unconditional diameter-graph classification including the metric equality exception. -/
theorem physical_root_two_graph (S : Set Plane) {D d : ℝ} (Dpos : 0<D) (gap : 2*d^2≤D^2)
    (upper : ∀ a b : S, sqDist a b≤D^2)
    (levels : ∀ a b : S, sqDist a b=D^2 ∨ sqDist a b≤d^2) :
    let G := maximumGraph S D
    SquareDistances S D d ∨ (∀ u v, ¬G.Adj u v) ∨
      (∃ a, ∀ u v, G.Adj u v → u=a ∨ v=a) ∨ DoubleStar G ∨ FiveCycle G ∨ TriangleLeaves G := by
  rcases cross_or_square S Dpos gap levels with cross|square
  · exact Or.inr (one_cross_classification _ (diameter_unique_common S Dpos upper) cross)
  · exact Or.inl square

end Erdos132.DiameterGraph

#print axioms Erdos132.DiameterGraph.cross_or_square
#print axioms Erdos132.DiameterGraph.physical_root_two_graph
