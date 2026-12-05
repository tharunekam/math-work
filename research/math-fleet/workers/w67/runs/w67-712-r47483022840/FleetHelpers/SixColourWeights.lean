import FleetHelpers.TemplateCompression
import Mathlib.Tactic.NormNum

/-! A maximal template on six colours, indexed 0,1,2,3,4,5 by a,b,c,d,e,f.
The list of accepted unordered colour triples is encoded in the formula,
with the multinomial coefficient of each word. -/
noncomputable section
namespace FleetHelpers.SixColourWeights
open FleetHelpers.TemplateCompression
def density (a b c d e f : ℝ) : ℝ :=
  3*a*a*e +
  3*a*a*f +
  3*a*b*b +
  6*a*b*e +
  6*a*b*f +
  6*a*c*e +
  6*a*c*f +
  3*a*d*d +
  6*a*d*e +
  3*b*b*d +
  6*b*c*d +
  6*b*c*e +
  6*b*c*f +
  6*b*d*f +
  3*b*e*e +
  6*b*e*f +
  3*c*c*e +
  3*c*c*f +
  3*c*d*d +
  6*c*d*e +
  3*d*d*f +
  3*d*e*e +
  6*d*e*f +
  3*e*f*f

theorem exact_chord (a b c d e f : ℝ) :
    (a+c)*density a b c d e f =
    a*density (a+c) b 0 d e f+c*density 0 b (a+c) d e f := by
  unfold density
  ring

theorem boundary_reduction (a b c d e f : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    density a b c d e f ≤ density (a+c) b 0 d e f ∨
    density a b c d e f ≤ density 0 b (a+c) d e f := by
  rcases ha.eq_or_lt with eq | ha'
  · subst a
    exact Or.inr (by simp)
  rcases hc.eq_or_lt with eq | hc'
  · subst c
    exact Or.inl (by simp)
  exact endpoint_of_chord ha' hc' (exact_chord a b c d e f).le

theorem sharp_witness : density (1/3) (1/3) 0 0 (1/3) 0 = 5/9 := by
  norm_num [density]

theorem upper_of_both_faces (a b c d e f u : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hl : density (a+c) b 0 d e f ≤ u) (hr : density 0 b (a+c) d e f ≤ u) :
    density a b c d e f ≤ u := by
  rcases boundary_reduction a b c d e f ha hc with h | h
  · exact h.trans hl
  · exact h.trans hr

end FleetHelpers.SixColourWeights
