import Init

namespace Erdos132.CircleSpectrumBudget

/-- If the quotient set is not smaller than three halves of the circular
support, its two-to-one chord map already bounds the support. -/
theorem large_quotient {b d h : Nat} (ratios : h ≤ 2*d+1) (large : 3*b ≤ 2*h) :
    3*b ≤ 4*d+2 := by omega

/-- Even regular host, reflection through opposite edges. -/
theorem even_edge {b d m t j : Nat} (host : b+t = 2*m) (old : m≤d)
    (loss : j ≤ d-m+t/2) (spokes : 2*m ≤ 4*j+4) : 3*b ≤ 4*d+4 := by omega

/-- Odd regular host, one fixed vertex. -/
theorem odd_vertex {b d m t j : Nat} (host : b+t=2*m+1) (old : m≤d)
    (loss : j ≤ d-m+(t+1)/2) (spokes : 2*m+1 ≤ 4*j+1) : 3*b ≤ 4*d+4 := by omega

/-- Even regular host, reflection through opposite vertices. -/
theorem even_vertex {b d m t j : Nat} (host : b+t=2*m) (old : m≤d)
    (loss : j ≤ d-m+(t+2)/2) (spokes : 2*m ≤ 4*j) : 3*b ≤ 4*d+4 := by omega

/-- Combined threshold, including a point off all axes. -/
theorem threshold {b d h : Nat} (ratios : h ≤ 2*d+1)
    (cases : 3*b ≤ 2*h ∨ b ≤ d ∨ ∃ m t j : Nat, m ≤ d ∧
      ((b+t=2*m ∧ j ≤ d-m+t/2 ∧ 2*m ≤ 4*j+4) ∨
       (b+t=2*m+1 ∧ j ≤ d-m+(t+1)/2 ∧ 2*m+1 ≤ 4*j+1) ∨
       (b+t=2*m ∧ j ≤ d-m+(t+2)/2 ∧ 2*m ≤ 4*j))) :
    3*b ≤ 4*d+4 := by
  rcases cases with q | off | ⟨m,t,j,old,edge | odd | vertex⟩
  · have := large_quotient ratios q
    omega
  · omega
  · exact even_edge edge.1 old edge.2.1 edge.2.2
  · exact odd_vertex odd.1 old odd.2.1 odd.2.2
  · exact even_vertex vertex.1 old vertex.2.1 vertex.2.2

end Erdos132.CircleSpectrumBudget
#print axioms Erdos132.CircleSpectrumBudget.threshold
