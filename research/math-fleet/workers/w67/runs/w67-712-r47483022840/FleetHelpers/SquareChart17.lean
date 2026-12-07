prelude
import FleetHelpers.SquareCell

namespace FleetHelpers.SquarePolar
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem rays17 : checkRays 6 false [⟨2,2,2,0,2⟩,⟨2,2,0,2,2⟩,⟨2,2,0,2,0⟩,⟨2,2,0,0,2⟩,⟨2,1,1,1,1⟩] = true := by decide +kernel

theorem cell17 (t a b c d : Int)
    (h0 : 0 ≤ ((-t)+a+b)) (h1 : 0 ≤ ((-t)+c+d)) (h2 : 0 ≤ (a+(-d))) (h3 : 0 ≤ (t+(-b)+(-c))) (h4 : 0 ≤ ((2)*t+(-2)*a)) :
    0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩ := by
  apply withHigh
  · change t ≤ a+b+c+d
    omega
  · apply unscale
    apply checks _ _ _ rays17
    have combo := coneFive (⟨2,2,2,0,2⟩ : Vec) (⟨2,2,0,2,2⟩ : Vec) (⟨2,2,0,2,0⟩ : Vec) (⟨2,2,0,0,2⟩ : Vec) (⟨2,1,1,1,1⟩ : Vec) ((-t)+a+b) ((-t)+c+d) (a+(-d)) (t+(-b)+(-c)) ((2)*t+(-2)*a) h0 h1 h2 h3 h4
    have eq : sumFive (scale ((-t)+a+b) (⟨2,2,2,0,2⟩ : Vec)) (scale ((-t)+c+d) (⟨2,2,0,2,2⟩ : Vec)) (scale (a+(-d)) (⟨2,2,0,2,0⟩ : Vec)) (scale (t+(-b)+(-c)) (⟨2,2,0,0,2⟩ : Vec)) (scale ((2)*t+(-2)*a) (⟨2,1,1,1,1⟩ : Vec)) = scale 2 ⟨t,a,b,c,d⟩ := by
      unfold sumFive scale plus
      congr 1 <;> dsimp only <;> omega
    exact eq ▸ combo

#print axioms cell17
end FleetHelpers.SquarePolar
