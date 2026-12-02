import Std.Tactic

/-!
Quantified arithmetic audit of the independently reviewed structured-filter
argument.  These are integer/natural-number bounds only, not an assertion that
a Hankel kernel has the specified factorization or that the full problem is
solved.  All origins k and all degrees satisfying the displayed hypotheses
are quantified; no bounded numerical testing is used in these proofs.
-/

namespace ShallitStructuredIndexAudit

def alignmentOffset (k : Nat) : Nat := 4 * ((k + 3) / 4) - k

theorem alignment (k : Nat) :
    alignmentOffset k ≤ 3 ∧ (k + alignmentOffset k) % 4 = 0 := by
  simp only [alignmentOffset]
  omega

/-- The parent width and number of complete aligned rows. -/
def parentWidth (s r : Nat) : Nat := s + r

def parentRows (d r b : Nat) : Nat := (d - 3 * r + 1 - b) / 4

theorem large_degree_bounds (s r d b : Nat)
    (hr : r ≤ 3) (hb : b ≤ 3) (hd : d = 4 * s + r) (hlarge : 63 ≤ d) :
    16 ≤ parentWidth s r ∧
    parentRows d r b ≤ parentWidth s r ∧
    parentWidth s r ≤ parentRows d r b + 5 ∧
    3 * (parentWidth s r - parentRows d r b) < parentWidth s r := by
  simp only [parentWidth, parentRows]
  omega

theorem deficit_by_remainder_degree (s r d b : Nat)
    (hr : r ≤ 3) (hb : b ≤ 3) (hd : d = 4 * s + r) (hlarge : 63 ≤ d) :
    (r = 0 → parentWidth s r - parentRows d r b ≤ 1) ∧
    (r = 1 → parentWidth s r - parentRows d r b = 2) ∧
    (r = 2 → parentWidth s r - parentRows d r b ≤ 4) ∧
    (r = 3 → parentWidth s r - parentRows d r b = 5) := by
  simp only [parentWidth, parentRows]
  omega

/-- Once the duplicate argument supplies 2u <= deficit, the period reaches the base. -/
theorem period_at_least_sixteen (s r d b u tau : Nat)
    (hr : r ≤ 3) (hb : b ≤ 3) (hd : d = 4 * s + r) (hlarge : 63 ≤ d)
    (hu : 2 * u ≤ parentWidth s r - parentRows d r b)
    (htau : tau + u = parentWidth s r) : 16 ≤ tau := by
  simp only [parentWidth, parentRows] at *
  omega

/-- The residual recurrence order is at most two whenever it is nonnegative. -/
theorem residual_degree_bound (s r d b u : Nat)
    (hr : r ≤ 3) (hb : b ≤ 3) (hd : d = 4 * s + r) (hlarge : 63 ≤ d)
    (hu : 2 * u ≤ parentWidth s r - parentRows d r b)
    (hnonnegative : 3 * r ≤ 4 * u) : 4 * u - 3 * r ≤ 2 := by
  simp only [parentWidth, parentRows] at *
  omega

theorem periodic_zero_count (d a b : Nat)
    (hlarge : 63 ≤ d) (ha : a ≤ 3) (hb : b ≤ 3) :
    d - 5 ≤ d + 1 - a - b ∧ 12 < d + 1 - a - b := by
  omega

end ShallitStructuredIndexAudit

#print axioms ShallitStructuredIndexAudit.alignment
#print axioms ShallitStructuredIndexAudit.large_degree_bounds
#print axioms ShallitStructuredIndexAudit.deficit_by_remainder_degree
#print axioms ShallitStructuredIndexAudit.period_at_least_sixteen
#print axioms ShallitStructuredIndexAudit.residual_degree_bound
#print axioms ShallitStructuredIndexAudit.periodic_zero_count
