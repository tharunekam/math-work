prelude
import FleetHelpers.SquareCell

namespace FleetHelpers.SquarePolar
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem rays29 : checkRays 6 false [⟨2,2,2,0,2⟩,⟨2,2,2,0,0⟩,⟨2,1,1,1,1⟩,⟨2,0,2,2,0⟩,⟨2,0,2,0,2⟩] = true := by decide +kernel

theorem cell29 (t a b c d : Int)
    (h0 : 0 ≤ ((-2)*t+a+b+c+d)) (h1 : 0 ≤ (t+(-c)+(-d))) (h2 : 0 ≤ ((2)*t+(-2)*b)) (h3 : 0 ≤ ((-t)+b+c)) (h4 : 0 ≤ (t+(-a)+(-c))) :
    0 ≤ cubeScore 6 ⟨t,a,b,c,d⟩ := by
  apply withHigh
  · change t ≤ a+b+c+d
    omega
  · apply unscale
    apply checks _ _ _ rays29
    have combo := coneFive (⟨2,2,2,0,2⟩ : Vec) (⟨2,2,2,0,0⟩ : Vec) (⟨2,1,1,1,1⟩ : Vec) (⟨2,0,2,2,0⟩ : Vec) (⟨2,0,2,0,2⟩ : Vec) ((-2)*t+a+b+c+d) (t+(-c)+(-d)) ((2)*t+(-2)*b) ((-t)+b+c) (t+(-a)+(-c)) h0 h1 h2 h3 h4
    have eq : sumFive (scale ((-2)*t+a+b+c+d) (⟨2,2,2,0,2⟩ : Vec)) (scale (t+(-c)+(-d)) (⟨2,2,2,0,0⟩ : Vec)) (scale ((2)*t+(-2)*b) (⟨2,1,1,1,1⟩ : Vec)) (scale ((-t)+b+c) (⟨2,0,2,2,0⟩ : Vec)) (scale (t+(-a)+(-c)) (⟨2,0,2,0,2⟩ : Vec)) = scale 2 ⟨t,a,b,c,d⟩ := by
      unfold sumFive scale plus
      congr 1 <;> dsimp only <;> omega
    exact eq ▸ combo

#print axioms cell29
end FleetHelpers.SquarePolar
