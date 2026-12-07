prelude
import FleetHelpers.SquareCell

namespace FleetHelpers.SquarePolar
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem rays14 : checkRays 6 false [⟨2,2,2,0,2⟩,⟨2,2,0,2,2⟩,⟨2,1,1,1,1⟩,⟨2,0,2,2,0⟩,⟨2,0,2,0,2⟩] = true := by decide +kernel

theorem cell14 (t a b c d : Int)
    (h0 : 0 ≤ ((-t)+a+b)) (h1 : 0 ≤ ((-t)+c+d)) (h2 : 0 ≤ ((4)*t+(-2)*b+(-2)*c+(-2)*d)) (h3 : 0 ≤ ((-t)+b+c)) (h4 : 0 ≤ ((-a)+d)) :
    0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩ := by
  apply withHigh
  · change t ≤ a+b+c+d
    omega
  · apply unscale
    apply checks _ _ _ rays14
    have combo := coneFive (⟨2,2,2,0,2⟩ : Vec) (⟨2,2,0,2,2⟩ : Vec) (⟨2,1,1,1,1⟩ : Vec) (⟨2,0,2,2,0⟩ : Vec) (⟨2,0,2,0,2⟩ : Vec) ((-t)+a+b) ((-t)+c+d) ((4)*t+(-2)*b+(-2)*c+(-2)*d) ((-t)+b+c) ((-a)+d) h0 h1 h2 h3 h4
    have eq : sumFive (scale ((-t)+a+b) (⟨2,2,2,0,2⟩ : Vec)) (scale ((-t)+c+d) (⟨2,2,0,2,2⟩ : Vec)) (scale ((4)*t+(-2)*b+(-2)*c+(-2)*d) (⟨2,1,1,1,1⟩ : Vec)) (scale ((-t)+b+c) (⟨2,0,2,2,0⟩ : Vec)) (scale ((-a)+d) (⟨2,0,2,0,2⟩ : Vec)) = scale 2 ⟨t,a,b,c,d⟩ := by
      unfold sumFive scale plus
      congr 1 <;> dsimp only <;> omega
    exact eq ▸ combo

#print axioms cell14
end FleetHelpers.SquarePolar
