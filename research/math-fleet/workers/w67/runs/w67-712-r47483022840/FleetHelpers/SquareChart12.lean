prelude
import FleetHelpers.SquareCell

namespace FleetHelpers.SquarePolar
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem rays12 : checkRays 6 false [⟨2,2,2,0,0⟩,⟨2,2,0,2,0⟩,⟨2,2,0,0,2⟩,⟨2,1,1,1,1⟩,⟨2,0,2,0,0⟩] = true := by decide +kernel

theorem cell12 (t a b c d : Int)
    (h0 : 0 ≤ ((-t)+a+b)) (h1 : 0 ≤ (t+(-b)+(-d))) (h2 : 0 ≤ (t+(-b)+(-c))) (h3 : 0 ≤ ((-2)*t+(2)*b+(2)*c+(2)*d)) (h4 : 0 ≤ ((2)*t+(-a)+(-b)+(-c)+(-d))) :
    0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩ := by
  apply withHigh
  · change t ≤ a+b+c+d
    omega
  · apply unscale
    apply checks _ _ _ rays12
    have combo := coneFive (⟨2,2,2,0,0⟩ : Vec) (⟨2,2,0,2,0⟩ : Vec) (⟨2,2,0,0,2⟩ : Vec) (⟨2,1,1,1,1⟩ : Vec) (⟨2,0,2,0,0⟩ : Vec) ((-t)+a+b) (t+(-b)+(-d)) (t+(-b)+(-c)) ((-2)*t+(2)*b+(2)*c+(2)*d) ((2)*t+(-a)+(-b)+(-c)+(-d)) h0 h1 h2 h3 h4
    have eq : sumFive (scale ((-t)+a+b) (⟨2,2,2,0,0⟩ : Vec)) (scale (t+(-b)+(-d)) (⟨2,2,0,2,0⟩ : Vec)) (scale (t+(-b)+(-c)) (⟨2,2,0,0,2⟩ : Vec)) (scale ((-2)*t+(2)*b+(2)*c+(2)*d) (⟨2,1,1,1,1⟩ : Vec)) (scale ((2)*t+(-a)+(-b)+(-c)+(-d)) (⟨2,0,2,0,0⟩ : Vec)) = scale 2 ⟨t,a,b,c,d⟩ := by
      unfold sumFive scale plus
      congr 1 <;> dsimp only <;> omega
    exact eq ▸ combo

#print axioms cell12
end FleetHelpers.SquarePolar
