import RamseyRowBallMinority
import RamseyRowBallEveryLevel

namespace Erdos77RowBalls

/-- A long-radius improvement over the sharp small-radius ball estimate.
It is uniform over every graph avoiding red and blue K_k and every center,
without order, extremality, regularity or degree assumptions. -/
theorem long_radius_ball {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) {k D : ℕ} (large : 41≤k) (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (long : 3*29^((k-1)/10)≤D+1) :
    (puncturedBall G v D).card+3 ≤ (k-(k-1)/10+1)*(D+1) := by
  let t := (k-1)/10
  let j := (k-1)%10
  have dec : k=10*t+j+1 := by dsimp [t,j];omega
  have t4 : 4≤t := by dsimp [t];omega
  have rem : j≤9 := by dsimp [j];omega
  have residual : SimpleGraph.classicalRamsey (t+1) k≤3*29^t := by
    rw [dec]
    exact all_level_residual_upper t j rem
  have residualCost : SimpleGraph.classicalRamsey (t+1) k-1≤D := by
    change 3*29^t≤D+1 at long
    omega
  have cap := residual_punctured_ball_bound G v (D:=D) (s:=k-t-3) (by omega) red blue
  rw [show k-(k-t-3+2)=t+1 by omega] at cap
  change _ ≤ (k-t+1)*(D+1)
  calc
    _ ≤ (k-t-3+1)*(D+1)+D+2*D+3 := by omega
    _ = (k-t-3+1+3)*(D+1) := by ring
    _ = _ := by rw [show k-t-3+1+3=k-t+1 by omega]

/-- The ordinary coefficient is k−2. At long radii the improvement is at
least (floor((k−1)/10)−3)(D+1)+3 vertices in every actual ball. -/
theorem long_radius_saving {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) {k D : ℕ} (large : 41≤k) (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (long : 3*29^((k-1)/10)≤D+1) :
    (puncturedBall G v D).card+3+(((k-1)/10)-3)*(D+1) ≤ (k-2)*(D+1) := by
  have cap := Nat.add_le_add_right (long_radius_ball G v large red blue long) ((((k-1)/10)-3)*(D+1))
  rw [←Nat.add_mul,show k-(k-1)/10+1+((k-1)/10-3)=k-2 by omega] at cap
  exact cap

end Erdos77RowBalls

#print axioms Erdos77RowBalls.long_radius_ball
#print axioms Erdos77RowBalls.long_radius_saving
