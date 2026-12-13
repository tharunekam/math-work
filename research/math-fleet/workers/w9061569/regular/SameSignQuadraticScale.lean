import Mathlib

namespace Erdos552

/-- A positive integral quadratic discriminant which is not a square
is at least five. -/
theorem same_sign_discriminant_five (T P D : ℤ)
    (hD : D=T^2-4*P) (hp : 0<D)
    (hn : ∀ z : ℤ, D≠z^2) : 5≤D := by
  let k := T/2
  have hk : T=2*k ∨ T=2*k+1 := by
    dsimp [k]
    omega
  have hmod : D%4=0 ∨ D%4=1 := by
    rcases hk with hk | hk
    · rw [hk] at hD
      have h : D=4*(k*k-P) := by nlinarith only [hD]
      omega
    · rw [hk] at hD
      have h : D=4*(k*k+k-P)+1 := by nlinarith only [hD]
      omega
  have h1 : D≠1 := by simpa using hn 1
  have h4 : D≠4 := by simpa using hn 2
  omega

theorem same_sign_pair_energy (x y d : ℝ) :
    2*((x^2-d)^2+(y^2-d)^2) =
      (x^2+y^2-2*d)^2+(x+y)^2*(x-y)^2 := by ring

theorem same_sign_pair_energy_lower (x y d : ℝ) :
    (x+y)^2*(x-y)^2 ≤ 2*((x^2-d)^2+(y^2-d)^2) := by
  nlinarith only [same_sign_pair_energy x y d, sq_nonneg (x^2+y^2-2*d)]

theorem same_sign_pair_cube (x y d : ℝ) :
    2*(x^3+y^3)=(x+y)*(2*d+(x^2+y^2-2*d)+(x-y)^2) := by ring

theorem same_sign_bulk_energy (x y d B : ℝ)
    (ht : x+y= -1) (hp : x*y= -(d+B)) :
    (x^2-d)^2+(y^2-d)^2=2*d+1+4*B+2*B^2 := by
  have hs : x^2+y^2=1+2*(d+B) := by
    calc
      x^2+y^2=(x+y)^2-2*(x*y) := by ring
      _=1+2*(d+B) := by rw [ht,hp]; ring
  calc
    (x^2-d)^2+(y^2-d)^2 =
      (x^2+y^2)^2-2*(x*y)^2-2*d*(x^2+y^2)+2*d^2 := by ring
    _=2*d+1+4*B+2*B^2 := by rw [hs,hp]; ring

theorem same_sign_bulk_cube (x y d B : ℝ)
    (ht : x+y= -1) (hp : x*y= -(d+B)) :
    x^3+y^3= -3*(d+B)-1 := by
  calc
    x^3+y^3=(x+y)^3-3*(x*y)*(x+y) := by ring
    _= -3*(d+B)-1 := by rw [ht,hp]; ring

theorem same_sign_trace_integer (t : ℤ)
    (hn : t≠0) (hlo : 0≤1+t) (hhi : 1+t≤1) : t= -1 := by omega

end Erdos552

#print axioms Erdos552.same_sign_discriminant_five
#print axioms Erdos552.same_sign_pair_energy
#print axioms Erdos552.same_sign_pair_energy_lower
#print axioms Erdos552.same_sign_pair_cube
#print axioms Erdos552.same_sign_bulk_energy
#print axioms Erdos552.same_sign_bulk_cube
#print axioms Erdos552.same_sign_trace_integer
