prelude
import FleetHelpers.SquareCell

namespace FleetHelpers.SquarePolar
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem rays03 : checkRays 6 false [⟨2,2,0,2,0⟩,⟨2,0,2,2,0⟩,⟨2,1,1,1,1⟩,⟨2,0,0,2,2⟩,⟨2,0,0,2,0⟩] = true := by decide +kernel

theorem cell03 (t a b c d : Int)
    (h0 : 0 ≤ ((-t)+a+c)) (h1 : 0 ≤ ((-t)+b+c)) (h2 : 0 ≤ ((2)*t+(-2)*c)) (h3 : 0 ≤ ((-t)+c+d)) (h4 : 0 ≤ ((2)*t+(-a)+(-b)+(-c)+(-d))) :
    0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩ := by
  apply withHigh
  · change t ≤ a+b+c+d
    omega
  · apply unscale
    apply checks _ _ _ rays03
    have combo := coneFive (⟨2,2,0,2,0⟩ : Vec) (⟨2,0,2,2,0⟩ : Vec) (⟨2,1,1,1,1⟩ : Vec) (⟨2,0,0,2,2⟩ : Vec) (⟨2,0,0,2,0⟩ : Vec) ((-t)+a+c) ((-t)+b+c) ((2)*t+(-2)*c) ((-t)+c+d) ((2)*t+(-a)+(-b)+(-c)+(-d)) h0 h1 h2 h3 h4
    have eq : sumFive (scale ((-t)+a+c) (⟨2,2,0,2,0⟩ : Vec)) (scale ((-t)+b+c) (⟨2,0,2,2,0⟩ : Vec)) (scale ((2)*t+(-2)*c) (⟨2,1,1,1,1⟩ : Vec)) (scale ((-t)+c+d) (⟨2,0,0,2,2⟩ : Vec)) (scale ((2)*t+(-a)+(-b)+(-c)+(-d)) (⟨2,0,0,2,0⟩ : Vec)) = scale 2 ⟨t,a,b,c,d⟩ := by
      unfold sumFive scale plus
      congr 1 <;> dsimp only <;> omega
    exact eq ▸ combo

#print axioms cell03
end FleetHelpers.SquarePolar
