import Mathlib

namespace Erdos132.OrientedMetricMinors

abbrev Point := ℝ × ℝ

def distSq (p q : Point) : ℝ := (p.1-q.1)^2+(p.2-q.2)^2
def area (a b c : Point) : ℝ := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def crossTerm (a b d e : Point) : ℝ := distSq b d+distSq a e-distSq b e-distSq a d

/-- Oriented vector dot products use only the four cross distances. -/
theorem cross_term (a b d e : Point) :
    crossTerm a b d e = 2*((b.1-a.1)*(e.1-d.1)+(b.2-a.2)*(e.2-d.2)) := by
  unfold crossTerm distSq
  ring

/-- The two triangles may overlap in zero, one, or more sites. -/
theorem polarized_areas (a b c d e f : Point) :
    crossTerm a b d e*crossTerm a c d f-crossTerm a b d f*crossTerm a c d e =
    4*area a b c*area d e f := by
  simp only [cross_term, area]
  ring

theorem positive_minor {a b c d e f : Point} (abc : 0<area a b c) (def_ : 0<area d e f) :
    0 < crossTerm a b d e*crossTerm a c d f-crossTerm a b d f*crossTerm a c d e := by
  rw [polarized_areas]
  positivity

#print axioms cross_term
#print axioms polarized_areas
#print axioms positive_minor
end Erdos132.OrientedMetricMinors
