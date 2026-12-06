import Mathlib

namespace SplitShapeBinary

/-- Norm comparison after a square-height specialization. -/
theorem squareHeightNorm (g m h z : ℤ)
    (hn : g^2 * z^2 = g^2 + m^2 * h * (h + 1)) :
    (2*g*z)^2 - (m*(2*h+1))^2 = 4*g^2 - m^2 := by
  linear_combination 4 * hn

/-- Integer quartic governing both the height and the factor-pair gap. -/
theorem fixedGapNorm (n d z : ℤ)
    (hn : (4*d*z)^2 = (n^2-d^2) * (n^2-d^2-4)^2 + 16*d^2) :
    (8*d*z)^2 = (2*n^3 - (3*d^2+8)*n)^2 +
      d^2 * ((3*d^2+16)*n^2 - 4*d^2*(d^2+8)) := by
  linear_combination 4 * hn

/-- Factorization used at an even Pell index. -/
theorem evenIndexFactor (L u v : ℤ) (hn : u^2 - 2*L*u*v + v^2 = 1) :
    ((2*L*u-v)+u)*(u-v) = 2*(L*u-v)*u + 1 := by
  linear_combination hn

/-- The form to which Yuan and Li's odd-coefficient theorem applies. -/
theorem evenIndexQuartic (L u v x : ℤ) (hn : u^2 - 2*L*u*v + v^2 = 1)
    (hx : x^2 = u-v) :
    (L+1)*x^4 - (L-1)*(u+v)^2 = 2 := by
  have hpow : x^4 = (u-v)^2 := calc
    x^4 = (x^2)^2 := by ring
    _ = (u-v)^2 := by rw [hx]
  rw [hpow]
  linear_combination 2 * hn

/-- Signed trace comparison on the exceptional rational shape. Replacing q by
    its negative gives the second trace sign. -/
theorem exceptionalTraceGap (T Z p q : ℤ)
    (ht : 2624*T^2 - 2625*Z^2 = 275456)
    (hp : q^2 - 4305*p^2 = -4304) :
    (2624*4304)^2 * (64 + (T^2-105)*(p^2-1)) =
      (40*4305*Z*q-2624*T*p)^2 +
      4305 * (1377280^2 - (2624*T*p-40*Z*q)^2) := by
  linear_combination
    (2624*4304*(4305*p^2-4304)) * ht - (4304*4305*1600*Z^2) * hp

end SplitShapeBinary
