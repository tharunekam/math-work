import Mathlib

namespace Erdos77UniformDegree

theorem degree_bound (m p k t d : ℝ) (ht : 1 < t)
    (h : (d-k)*(t-1) ≤ p*(m-1)) :
    d ≤ k+p*(m-1)/(t-1) := by
  have hh := (le_div_iff₀ (sub_pos.mpr ht)).2 h
  linarith only [hh]

theorem cross_bound (m q p x D : ℝ) (hpos : 0 < m-q-D)
    (h : (m-q)*(x-p) ≤ x*D) :
    x ≤ p*(m-q)/(m-q-D) := by
  apply (le_div_iff₀ hpos).2
  nlinarith only [h]

theorem row_bound (m l p k t d a x : ℝ) (ht : 1 < t)
    (h : (d-k)*(t-1)+(l-a)*(m-1-x) ≤ p*(m-1)) :
    d ≤ k+(p*(m-1)-(l-a)*(m-1-x))/(t-1) := by
  have h' : (d-k)*(t-1) ≤ p*(m-1)-(l-a)*(m-1-x) := by linarith only [h]
  have hh := (le_div_iff₀ (sub_pos.mpr ht)).2 h'
  linarith only [hh]

#print axioms degree_bound
#print axioms cross_bound
#print axioms row_bound

end Erdos77UniformDegree
