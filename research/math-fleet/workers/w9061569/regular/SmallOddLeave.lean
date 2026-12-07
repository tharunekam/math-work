import Mathlib.Tactic

namespace Erdos552

/-- The boundary commutator of an odd-degree leave path forces a
distance-three original edge and an endpoint degree excess of two.
The variable k is half of (interior degree minus endpoint degree). -/
theorem odd_leave_path_boundary (b k : ℤ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (h : -1 - b = 2*k) :
    b = 1 ∧ k = -1 := by
  omega

/-- A path with at least six odd-degree vertices has this incompatible
prefix. The equations are the distance-two commutator in path order;
g1=g2 and g3=g4 come from the unmatched consecutive leave edges. -/
theorem odd_leave_path_six_prefix_impossible
    (g0 g1 g2 g3 g4 b0 b1 b2 k : ℤ)
    (hb0 : 0 ≤ b0 ∧ b0 ≤ 1)
    (hb1 : 0 ≤ b1 ∧ b1 ≤ 1)
    (hb2 : 0 ≤ b2 ∧ b2 ≤ 1)
    (h0 : -1-b0 = g2-g0)
    (hpar : g2-g0 = 2*k)
    (h1 : 1+b0-b1 = g3-g1)
    (h2 : -1+b1-b2 = g4-g2)
    (h12 : g1 = g2) (h34 : g3 = g4) : False := by
  omega

/-- In a uniform-degree six-cycle component the two distance-three
chord equations contradict symmetry. -/
theorem odd_leave_six_cycle_impossible (b0 b1 b3 b4 : ℤ)
    (hb0 : 0 ≤ b0 ∧ b0 ≤ 1)
    (hb1 : 0 ≤ b1 ∧ b1 ≤ 1)
    (hb3 : 0 ≤ b3 ∧ b3 ≤ 1)
    (h1 : 1+b0 = b1)
    (h4 : b3 = 1+b4)
    (hsym : b1 = b4) : False := by
  omega

/-- In a longer uniform-degree odd leave cycle the two indicated
commutator equations force the edges 1--4 and 0--5. The alternating
original edges 0--1 and 4--5 then complete a four-cycle. -/
theorem odd_leave_cycle_forced_chords (b0 b1 cprev c0 : ℤ)
    (hb0 : 0 ≤ b0 ∧ b0 ≤ 1)
    (hb1 : 0 ≤ b1 ∧ b1 ≤ 1)
    (hcprev : 0 ≤ cprev ∧ cprev ≤ 1)
    (hc0 : 0 ≤ c0 ∧ c0 ≤ 1)
    (h1 : 1+b0 = b1)
    (h2 : b1+cprev = b0+c0) : b1 = 1 ∧ c0 = 1 := by
  omega

/-- Aggregated cross-block commutator between an odd private pair
and an odd four-cycle leave component. a and b are half of the
two endpoint-degree differences from the common cycle degree. -/
theorem odd_leave_pair_cycle_cross_zero (u v a b : ℤ)
    (hu0 : 0 ≤ u) (hu2 : u ≤ 2)
    (hv0 : 0 ≤ v) (hv2 : v ≤ 2)
    (h1 : 2*u-v = 2*a*(4-u))
    (h2 : 2*v-u = 2*b*(4-v)) :
    u = 0 ∧ v = 0 ∧ a = 0 ∧ b = 0 := by
  interval_cases u <;> interval_cases v <;> norm_num at * <;> omega

end Erdos552

#print axioms Erdos552.odd_leave_path_boundary
#print axioms Erdos552.odd_leave_path_six_prefix_impossible
#print axioms Erdos552.odd_leave_six_cycle_impossible
#print axioms Erdos552.odd_leave_cycle_forced_chords
#print axioms Erdos552.odd_leave_pair_cycle_cross_zero
