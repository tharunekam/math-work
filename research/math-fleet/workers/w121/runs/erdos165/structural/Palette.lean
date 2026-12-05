import Structural

namespace Ramsey165.Structural

/-- Three marginal event probabilities and their independent joint probability. -/
private theorem three_palette (x y z : ℚ) (hx : 0 ≤ x ∧ x ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1) :
    x+y+z ≤ 2+x*y*z := by
  have xy : x*y ≤ 1 := by
    calc
      _ ≤ 1*1 := mul_le_mul hx.2 hy.2 hy.1 zero_le_one
      _ = _ := one_mul _
  have h₁ := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)
  have h₂ := mul_nonneg (sub_nonneg.mpr xy) (sub_nonneg.mpr hz.2)
  nlinarith

/-- Per-triangle fractional palette bound. The nine variables are ordered
by triangle side and then by color. Each of the six products is a rainbow
assignment, and each marginal weight appears in two assignments. -/
theorem fractional_palette
    {a b c d e f g h i : ℚ} (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1)
    (hc : 0≤c ∧ c≤1) (hd : 0≤d ∧ d≤1) (he : 0≤e ∧ e≤1)
    (hf : 0≤f ∧ f≤1) (hg : 0≤g ∧ g≤1) (hh : 0≤h ∧ h≤1)
    (hi : 0≤i ∧ i≤1) :
    2*(a+b+c+d+e+f+g+h+i) ≤ 12+
      (a*e*i+a*f*h+b*d*i+b*f*g+c*d*h+c*e*g) := by
  linarith [three_palette a e i ha he hi, three_palette a f h ha hf hh,
    three_palette b d i hb hd hi, three_palette b f g hb hf hg,
    three_palette c d h hc hd hh, three_palette c e g hc he hg]

end Ramsey165.Structural

#print axioms Ramsey165.Structural.fractional_palette
