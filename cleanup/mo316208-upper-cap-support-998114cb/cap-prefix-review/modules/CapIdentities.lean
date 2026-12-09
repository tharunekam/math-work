import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace MO316208Caps

def weight (a b : ℚ) : ℚ := 1 / (a ^ 2 - b ^ 2)

theorem weight_reverse (a b : ℚ) : weight b a = -weight a b := by
  simp only [weight, ← neg_sub (a ^ 2) (b ^ 2), div_neg]

/-- The long bridge joins a moving high vertex to a fixed even low vertex. -/
theorem long_bridge (x k : ℚ) (hk : 0 < k) (hx : 3 * k < x) :
    weight (x - 3*k) (x - k) + weight x (2*k) +
      weight (x + 3*k) (x + k) = 0 := by
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hm : x - 2*k ≠ 0 := by linarith
  have hp : x + 2*k ≠ 0 := by linarith
  unfold weight
  rw [show (x-3*k)^2-(x-k)^2 = -4*k*(x-2*k) by ring,
      show x^2-(2*k)^2 = (x-2*k)*(x+2*k) by ring,
      show (x+3*k)^2-(x+k)^2 = 4*k*(x+2*k) by ring]
  field_simp (disch := linarith)
  ring

theorem long_bridge_reverse (x k : ℚ) (hk : 0 < k) (hx : 3 * k < x) :
    weight (x - k) (x - 3*k) + weight (2*k) x +
      weight (x + k) (x + 3*k) = 0 := by
  simp only [weight_reverse (x-3*k) (x-k), weight_reverse x (2*k),
    weight_reverse (x+3*k) (x+k)]
  linear_combination -(long_bridge x k hk hx)

/-- Factoring equal-midpoint edges supports symbolic cap certificates. -/
theorem weight_midpoint (h d : ℚ) :
    weight (h+d) (h-d) = (1 / (4*d)) * (1/h) := by
  unfold weight
  rw [show (h+d)^2-(h-d)^2 = (4*d)*h by ring]
  simp [mul_comm]

theorem weight_high (n a b : ℚ) :
    weight (n-a) (n-b) = (1/(2*(b-a))) * (1/(n-(a+b)/2)) := by
  unfold weight
  rw [show (n-a)^2-(n-b)^2 = (2*(b-a))*(n-(a+b)/2) by ring]
  simp [mul_comm]

/-- The two simple poles of an arbitrary fixed low label, including odd labels. -/
theorem weight_bridge (n u l : ℚ) (hl : 0 < l) (hn : u+l < n) :
    weight (n-u) l = (1/(2*l)) *
      (1/(n-(u+l)) - 1/(n-(u-l))) := by
  unfold weight
  rw [show (n-u)^2-l^2 = (n-(u+l))*(n-(u-l)) by ring]
  field_simp (disch := linarith)
  ring

#print axioms long_bridge
#print axioms long_bridge_reverse
#print axioms weight_midpoint
#print axioms weight_high
#print axioms weight_bridge

end MO316208Caps
