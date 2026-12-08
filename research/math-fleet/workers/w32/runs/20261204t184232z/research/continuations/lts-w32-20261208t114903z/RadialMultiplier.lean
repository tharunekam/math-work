import Mathlib

namespace Fleet661RadialMultiplier

def normSq (x y : ℤ) : ℤ := x*x+y*y

theorem actual_norm_collision_expansion
    (r s x y v w v' w' : ℤ)
    (h : normSq (r*x+s*y-(r*v-s*w)) (r*y-s*x-(s*v+r*w)) =
         normSq (r*x+s*y-(r*v'-s*w')) (r*y-s*x-(s*v'+r*w'))) :
    (r*r+s*s) * (normSq v w - normSq v' w') =
      2 * ((r*r-s*s)*(x*(v-v')+y*(w-w')) +
           2*r*s*(y*(v-v')-x*(w-w'))) := by
  unfold normSq at h ⊢
  nlinarith only [h]

theorem separation_budget_impossible (D U T V V' : ℕ)
    (hU : D ≤ U*V*V') (hV : V ≤ T) (hV' : V' ≤ T)
    (hD : U*T*T < D) : False := by
  have h1 : U*V ≤ U*T := Nat.mul_le_mul_left U hV
  have h2 : U*V*V' ≤ U*T*T :=
    Nat.mul_le_mul h1 hV'
  omega

theorem diameter_sq_bound (x y u v T : ℝ)
    (h1 : x*x+y*y ≤ T) (h2 : u*u+v*v ≤ T) :
    (x-u)*(x-u)+(y-v)*(y-v) ≤ 4*T := by
  nlinarith [sq_nonneg (x+u), sq_nonneg (y+v)]

end Fleet661RadialMultiplier
