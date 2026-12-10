import Mathlib

namespace W57.CorePhaseBudget

/-- Euler count and the hereditary active-pair row count give the linear defect budget.
The inherited planar embedding and its face counts are geometric inputs. -/
theorem inherited_defect_budget (s m k b e P : ℝ)
    (hb : 0 ≤ b) (he : 0 ≤ e)
    (heuler : m = 2*s - 2 - (b+e)/2)
    (hrow : 2*s ≤ m+k+2) (hP : P ≤ b+5*e) :
    P ≤ 10*k := by
  linarith

/-- The original matching splits into short rhombus diagonals, off-core pairs,
and an interface bounded by the defect perimeter. -/
theorem matching_split (n s m r o x P : ℝ)
    (hm : n < 12*m) (hsplit : m = r+o+x)
    (hx : x ≤ P) (ho : 2*o ≤ n-s) :
    n/12-P < r+o ∧ s/2-5*n/12-P < r := by
  constructor <;> linarith

/-- Eight-neighbor disk-area scalar consequence. -/
theorem short_neighbor_count (N : ℕ)
    (h : (N : ℝ)+1 ≤ (31/10 : ℝ)^2) : N ≤ 8 := by
  have hlt : (N : ℝ) < 9 := by nlinarith
  have hlt' : N < 9 := by exact_mod_cast hlt
  omega

/-- A finite phase concentration threshold. The geometric angular-capacity estimate
is a hypothesis. This is its substitution with L=16 and h=1/(100000*j). -/
theorem phase_concentration_threshold (D j B E a : ℝ)
    (hj : 1 ≤ j) (hD : 100000*j ≤ D)
    (hB : B ≤ D/8) (ha : a ≤ 1/4000)
    (hcount : D ≤ B+4+(22/7)*D/16+100000*j*E
        +1156*(D*(a+(44/7)/100000)+3*j)) :
    D/800000 < j*E := by
  have hD0 : 0 ≤ D := by linarith
  have hDa := mul_le_mul_of_nonneg_left ha hD0
  by_contra! hsmall
  nlinarith

#print axioms inherited_defect_budget
#print axioms matching_split
#print axioms short_neighbor_count
#print axioms phase_concentration_threshold

end W57.CorePhaseBudget
