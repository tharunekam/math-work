import Mathlib

namespace FleetHelpers.OccupancyRecursiveOddTripleDefect

/-- When q is odd, the degree of the uncovered/excess defect multigraph is even. -/
theorem even_defect_degree (q n u e : ℕ) (hq : q % 2 = 1)
    (h : 2 * n + u + 1 = q + e) : (u + e) % 2 = 0 := by
  omega

/-- On eleven labels the incidence congruence excludes all defect totals at
most two except full shadow with excess two, once total one is excluded. -/
theorem eleven_small_defect (m u d : ℕ) (h : 3 * m + u = 55 + d)
    (hne : u + d ≠ 1) (hsmall : u + d ≤ 2) : u = 0 ∧ d = 2 := by
  omega

/-- Two loopless edges, with both endpoints of the first edge of even total
degree in the two-edge multigraph, must have identical unordered endpoints. -/
theorem two_even_edges (a b c d : ℕ) (hab : a ≠ b)
    (ha : (1 + (if a = c then 1 else 0) + (if a = d then 1 else 0)) % 2 = 0)
    (hb : (1 + (if b = c then 1 else 0) + (if b = d then 1 else 0)) % 2 = 0) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hac : a = c
  · have hbc : b ≠ c := by
      intro h
      exact hab (hac.trans h.symm)
    have hbd : b = d := by
      by_contra hn
      simp [hbc, hn] at hb
    exact Or.inl ⟨hac, hbd⟩
  · have had : a = d := by
      by_contra hn
      simp [hac, hn] at ha
    have hbd : b ≠ d := by
      intro h
      exact hab (had.trans h.symm)
    have hbc : b = c := by
      by_contra hn
      simp [hn, hbd] at hb
    exact Or.inr ⟨had, hbc⟩

/-- Doubled binomial cap for the excess of one pair. -/
theorem excess_cap (q x : ℕ) (hx : x ≤ q - 3) :
    x * (x - 1) ≤ (q - 4) * x := by
  have h : x - 1 ≤ q - 4 := by omega
  calc
    x * (x - 1) ≤ x * (q - 4) := Nat.mul_le_mul_left x h
    _ = (q - 4) * x := Nat.mul_comm _ _

end FleetHelpers.OccupancyRecursiveOddTripleDefect
