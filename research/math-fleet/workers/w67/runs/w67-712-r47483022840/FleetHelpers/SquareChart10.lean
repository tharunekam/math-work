prelude
import FleetHelpers.SquareCell

namespace FleetHelpers.SquarePolar
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem rays10 : checkRays 6 false [⟨1,1,1,0,1⟩,⟨1,1,0,1,1⟩,⟨1,0,1,1,1⟩,⟨1,0,1,1,0⟩,⟨1,0,1,0,1⟩] = true := by decide +kernel

theorem cell10 (t a b c d : Int)
    (h0 : 0 ≤ ((-2)*t+(2)*a+(2)*b)) (h1 : 0 ≤ ((2)*t+(-2)*b)) (h2 : 0 ≤ ((-4)*t+(2)*b+(2)*c+(2)*d)) (h3 : 0 ≤ ((2)*t+(-2)*d)) (h4 : 0 ≤ ((4)*t+(-2)*a+(-2)*b+(-2)*c)) :
    0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩ := by
  apply withHigh
  · change t ≤ a+b+c+d
    omega
  · apply unscale
    apply checks _ _ _ rays10
    have combo := coneFive (⟨1,1,1,0,1⟩ : Vec) (⟨1,1,0,1,1⟩ : Vec) (⟨1,0,1,1,1⟩ : Vec) (⟨1,0,1,1,0⟩ : Vec) (⟨1,0,1,0,1⟩ : Vec) ((-2)*t+(2)*a+(2)*b) ((2)*t+(-2)*b) ((-4)*t+(2)*b+(2)*c+(2)*d) ((2)*t+(-2)*d) ((4)*t+(-2)*a+(-2)*b+(-2)*c) h0 h1 h2 h3 h4
    have eq : sumFive (scale ((-2)*t+(2)*a+(2)*b) (⟨1,1,1,0,1⟩ : Vec)) (scale ((2)*t+(-2)*b) (⟨1,1,0,1,1⟩ : Vec)) (scale ((-4)*t+(2)*b+(2)*c+(2)*d) (⟨1,0,1,1,1⟩ : Vec)) (scale ((2)*t+(-2)*d) (⟨1,0,1,1,0⟩ : Vec)) (scale ((4)*t+(-2)*a+(-2)*b+(-2)*c) (⟨1,0,1,0,1⟩ : Vec)) = scale 2 ⟨t,a,b,c,d⟩ := by
      unfold sumFive scale plus
      congr 1 <;> dsimp only <;> omega
    exact eq ▸ combo

#print axioms cell10
end FleetHelpers.SquarePolar
