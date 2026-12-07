prelude
import Init.Omega

namespace MaximalTangentSolids

/-- Each isolated clique has five planes of degree four and counts its ten marked
points twice, so its disjoint incidence sum is positive and divisible by three. -/
theorem clique_disjoint_lower (d wt : Nat) (identity : d + 6*wt = 345) : 3 ≤ d := by omega

/-- The exceptional closed-neighborhood count before the final residue obstruction. -/
theorem component_capacity (components regularMixed exceptional deficit : Nat)
    (population : 5*components + regularMixed + exceptional = 72)
    (degree : 2*regularMixed + deficit ≤ 4*exceptional)
    (shortage : exceptional ≤ deficit) :
    144 ≤ 10*components + 5*deficit := by omega

/-- If the extremal residue 2c+deficit=30 occurs, almost every defective
vertex must have degree three; there is at most one unit of further deficiency. -/
theorem narrow_residue (c m n delta : Nat)
    (population : 5*c + m + n = 72)
    (degrees : 2*m + delta ≤ 4*n) (exceptional : n ≤ delta)
    (endpt : 2*c + delta = 30) :
    n=delta ∨ (n+1=delta ∧ 2*m+delta=4*n) := by omega

/-- Without the stronger exceptional-graph residue, incidence already gives 542. -/
theorem square_bound_542 (s half d gap ghalf c bad : Nat)
    (even : s=2*half) (gap_even : gap=2*ghalf)
    (capacity : 144≤10*c+5*gap)
    (squares : 9*s+2*d+3*gap=4968)
    (skew : 16*bad≤d) (clique : c≤7+bad) (zero : bad=0 → 3*c≤d) : s≤542 := by
  by_cases h : bad=0
  · have := zero h
    omega
  · omega

/-- Two skew solids cannot be the only exceptional pair amongst five cliques.
The stronger population residue therefore forces the remaining sum to at most 540. -/
theorem square_bound_540 (s half d gap c bad : Nat)
    (even : s=2*half) (gap_min : 6≤gap)
    (population : 32≤2*c+gap)
    (squares : 9*s+2*d+3*gap=4968)
    (skew : 16*bad≤d) (clique : c≤7+bad)
    (one : bad=1 → c≤4) (zero : bad=0 → 3*c≤d) : s≤540 := by
  by_cases z : bad=0
  · have hd : 3*c≤d := zero z
    omega
  · by_cases o : bad=1
    · have hc : c≤4 := one o
      omega
    · have hb : 2≤bad := by omega
      by_cases h : bad=2
      · have hc : c≤9 := by omega
        omega
      · have h3 : 3≤bad := by omega
        omega

/-- All arithmetically possible remaining classes and internal exceptional edges
when 2c+deficit=30 and every defective vertex has degree three. -/
theorem residual_configurations (single double edge n : Nat)
    (count : single + double + edge = 3)
    (degree : 4*single + 6*double + 2*edge = 3*n) :
    (single=3 ∧ double=0 ∧ edge=0 ∧ n=4) ∨
    (single=0 ∧ double=3 ∧ edge=0 ∧ n=6) ∨
    (single=1 ∧ double=1 ∧ edge=1 ∧ n=4) ∨
    (single=0 ∧ double=0 ∧ edge=3 ∧ n=2) := by
  have hs : single=0 ∨ single=1 ∨ single=2 ∨ single=3 := by omega
  rcases hs with hs | hs | hs | hs <;> subst single
  all_goals
    have hd : double=0 ∨ double=1 ∨ double=2 ∨ double=3 := by omega
    rcases hd with hd | hd | hd | hd <;> subst double <;> omega

end MaximalTangentSolids
