import Mathlib

namespace Erdos552

/-- Substituting a rank-based support budget in the isolate-union inequality. -/
theorem isolate_rank_cover_budget (N D s m C u : ℝ)
    (hD : 1 ≤ D) (hm : 0 ≤ m) (hu : 0 ≤ u)
    (hs : N-C-1 ≤ s)
    (hc : u*(s+D-1) ≤ (N-s)*(D-1)-s*m) :
    N*m + u*(N-C+D-2) ≤ (C+1)*(D-1+m) := by
  have hp : 0 ≤ (s-(N-C-1))*(u+D-1+m) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Dropping the nonnegative cover term gives the projective-deficit bound. -/
theorem isolate_rank_projective_budget (N D m C u : ℝ)
    (hD : 1 ≤ D) (hC : C ≤ N-1) (hu : 0 ≤ u)
    (h : N*m + u*(N-C+D-2) ≤ (C+1)*(D-1+m)) :
    N*m ≤ (C+1)*(D-1+m) := by
  have hp : 0 ≤ u*(N-C+D-2) := mul_nonneg hu (by linarith)
  linarith

/-- The nonresonant case gives at least half the order in the support budget. -/
theorem isolate_rank_half_order (N D m C : ℝ)
    (hN : 0 ≤ N) (hm : 0 < m) (hD : D-1 ≤ m)
    (hC : 0 ≤ C+1)
    (h : N*m ≤ (C+1)*(D-1+m)) : N ≤ 2*(C+1) := by
  have hp : 0 ≤ (C+1)*(m-(D-1)) := mul_nonneg hC (by linarith)
  by_contra hbad
  have hneg : 0 < (N-2*(C+1))*m := mul_pos (by linarith) hm
  nlinarith

/-- At the exact lower Ramsey boundary, the resonant maximum degree is odd. -/
theorem isolate_rank_even_degree_gap (d k D : ℤ)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hD : 1 ≤ D)
    (hEven : Even D) (hOdd : Odd (d+k+1))
    (hm : 0 ≤ D*(D-1)+1-(d^2+(2*k+1)*d+k^2)) :
    D ≥ d+k+2 := by
  by_contra h
  have hle : D ≤ d+k+1 := by omega
  have hne : D ≠ d+k+1 := by
    rintro rfl
    obtain ⟨a, ha⟩ := hEven
    obtain ⟨b, hb⟩ := hOdd
    omega
  have hle' : D ≤ d+k := by omega
  have hp : 0 ≤ (d+k-D)*(d+k+D-1) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

end Erdos552

#print axioms Erdos552.isolate_rank_cover_budget
#print axioms Erdos552.isolate_rank_projective_budget
#print axioms Erdos552.isolate_rank_half_order
#print axioms Erdos552.isolate_rank_even_degree_gap
