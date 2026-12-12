import Mathlib
namespace W32MultiResonance

theorem block_norms (t : ℤ) :
    (-13*t)^2+(30*t^2+1)^2 = (4*t^2+1)*(225*t^2+1) := by ring

theorem conjugate_block_norms (t : ℤ) :
    (17*t)^2+(1-30*t^2)^2 = (4*t^2+1)*(225*t^2+1) := by ring

theorem block_resonance (Q t : ℤ) :
    4*Q*(17*(-13*t))^2 = 4*Q*(13*(17*t))^2 := by ring

theorem norm_bezout (t : ℤ) :
    225*(4*t^2+1)-4*(225*t^2+1) = 221 := by ring

theorem block_real_parts (t : ℤ) :
    2*t*1-1*(15*t) = -13*t ∧ 2*t*1+1*(15*t) = 17*t := by
  constructor <;> ring

end W32MultiResonance
