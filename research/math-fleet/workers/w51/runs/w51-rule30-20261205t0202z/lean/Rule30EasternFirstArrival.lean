import Rule30DyadicAncestors

/-!
# First-arrival traces at eastern sites of the Rule 30 singleton

The first differing bit of two right-edge rows reaches the aligned vertical
observation sites at its own depth. Thus the first-arrival trace through age
`R` determines the whole starting prefix through depth `R`.

The Rule30PrizeKit module `Rule30RightPeriods` at revision `b388c9f` proves
right-column continuity and restart. Its diagonal antiperiod and spatial
zero-gap results also imply the sharp first differing age. Here the finite
record equivalence is proved directly for the Formal Conjectures singleton.
David L. Condrey's edge_rigidity (R30-20261201-8b4ba1) also establishes
spatial first-disagreement invariance under a common translation in time.
-/

namespace W51.EasternFirstArrival

open W51.Rewind W51.DyadicAncestors

/-- The eastern site at coordinate d, observed r ticks after its first black bit. -/
def trace (d r : ℕ) : Bool := Rule30.state (d+r) (d : ℤ)

private theorem read_entry (d r : ℕ) : (step^[r]) (actual d) r = trace d r := by
  rw [← actual_add d r]
  unfold actual trace
  congr 1
  omega

private theorem eq_of_false_xor (a b : Bool) (h : false = xor a b) : a = b := by
  cases a <;> cases b <;> simp_all

/-- Equality of finite vertical records is equivalent to equality of all
corresponding bits of the two starting right-edge rows. -/
theorem prefix_iff (d e R : ℕ) :
    (∀ r ≤ R, trace d r = trace e r) ↔ (∀ j ≤ R, actual d j = actual e j) := by
  constructor
  · intro readings j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro bound
      have lower (i : ℕ) (hi : i < j) : actual d i = actual e i := ih i hi (by omega)
      have delta := steps_difference j (actual d) (actual e) j lower
      rw [read_entry d j, read_entry e j, readings j bound] at delta
      exact eq_of_false_xor _ _ (by simpa using delta)
  · intro rows j bound
    rw [← read_entry d j, ← read_entry e j]
    exact steps_local j (actual d) (actual e) j (fun i hi => rows i (by omega))

/-- The first disagreement in spatial depth is also the exact first
disagreement in the aligned vertical records. -/
theorem first_at_depth (d e k : ℕ) (agree : ∀ j < k, actual d j = actual e j)
    (different : actual d k ≠ actual e k) :
    (∀ r < k, trace d r = trace e r) ∧ trace d k ≠ trace e k := by
  have prior (r : ℕ) (hr : r < k) : trace d r = trace e r :=
    (prefix_iff d e r).mpr (fun j hj => agree j (by omega)) r (Nat.le_refl _)
  refine ⟨prior, ?_⟩
  intro last
  apply different
  apply (prefix_iff d e k).mp _ k (Nat.le_refl _)
  intro r hr
  by_cases eq : r = k
  · simpa [eq] using last
  · exact prior r (by omega)

private theorem steps_prefix_iff (n : ℕ) (a b : Row) (R : ℕ) :
    (∀ j ≤ R, (step^[n]) a j = (step^[n]) b j) ↔ (∀ j ≤ R, a j = b j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    constructor
    · intro moved
      apply ih.mp
      intro j hj
      have rewind := back_local (step ((step^[n]) a)) (step ((step^[n]) b)) j
        (fun i hi => moved i (by omega))
      simpa only [back_step] using rewind
    · intro same j hj
      exact step_local _ _ j (fun i hi => ih.mpr same i (by omega))

/-- A common translation of eastern sites preserves every record length
through their first disagreement. In particular the first differing age
depends only on the distance between the two sites. -/
theorem common_shift (d e s R : ℕ) :
    (∀ r ≤ R, trace (d+s) r = trace (e+s) r) ↔
      (∀ r ≤ R, trace d r = trace e r) := by
  rw [prefix_iff (d+s) (e+s) R, prefix_iff d e R, actual_add d s, actual_add e s]
  exact steps_prefix_iff s (actual d) (actual e) R

/-- Sites at positive distance p disagree by age 2p, independently of the
starting site d. The opposite black edge of the age-p row gives the bound. -/
theorem distinct_sites (d p : ℕ) (positive : 0 < p) :
    ∃ r ≤ 2*p, trace d r ≠ trace (d+p) r := by
  classical
  by_contra none
  have same (r : ℕ) (hr : r ≤ 2*p) : trace d r = trace (d+p) r :=
    Classical.byContradiction fun bad => none ⟨r, hr, bad⟩
  have initial := (common_shift 0 p d (2*p)).mp
    (by simpa [Nat.add_comm p d] using same)
  have edge := (prefix_iff 0 p (2*p)).mp initial (2*p) (Nat.le_refl _)
  change Rule30.state 0 ((0 : ℤ) - ((2*p : ℕ) : ℤ)) =
    Rule30.state p ((p : ℤ) - ((2*p : ℕ) : ℤ)) at edge
  rw [W51.Rule30Strip.left_exterior 0 _ (by omega),
    show (p : ℤ) - ((2*p : ℕ) : ℤ) = -(p : ℤ) by omega,
    W51.Rule30Strip.left_edge p] at edge
  contradiction

/-- A dyadic displacement preserves an arbitrarily long specified prefix
of the trace, from any starting eastern site. -/
theorem dyadic_agreement (d k r : ℕ) (hr : r ≤ k) :
    trace (d+2^k) r = trace d r := by
  apply (prefix_iff (d+2^k) d k).mpr _ r hr
  intro j hj
  rw [actual_add]
  exact step_pow_two k (actual d) j hj

private theorem has_mismatch (p : ℕ) (positive : 0 < p) :
    ∃ r : ℕ, trace 0 r ≠ trace p r := by
  obtain ⟨r, _, bad⟩ := distinct_sites 0 p positive
  exact ⟨r, by simpa using bad⟩

/-- Least differing age for two eastern first-arrival records at distance p. -/
noncomputable def firstMismatch (p : ℕ) (positive : 0 < p) : ℕ :=
  Nat.find (has_mismatch p positive)

theorem firstMismatch_spec (p : ℕ) (positive : 0 < p) :
    trace 0 (firstMismatch p positive) ≠ trace p (firstMismatch p positive) :=
  Nat.find_spec (has_mismatch p positive)

theorem firstMismatch_min (p : ℕ) (positive : 0 < p) (r : ℕ)
    (earlier : r < firstMismatch p positive) : trace 0 r = trace p r := by
  classical
  exact not_not.mp (Nat.find_min (has_mismatch p positive) earlier)

private theorem agree_after_two_flips {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) :
    a = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- The first bit that flips at displacement p flips back when that
displacement is taken twice. The entire prefix through that bit returns. -/
theorem agree_through_doubled (p k : ℕ) (early : ∀ r < k, trace 0 r = trace p r)
    (bad : trace 0 k ≠ trace p k) :
    ∀ r ≤ k, trace 0 r = trace (2*p) r := by
  have add : p+p = 2*p := by omega
  have second (r : ℕ) (hr : r < k) : trace p r = trace (2*p) r := by
    have bit := (common_shift 0 p p r).mpr (fun i hi => early i (by omega)) r (Nat.le_refl _)
    simpa only [Nat.zero_add, add] using bit
  have flip : trace p k ≠ trace (2*p) k := by
    intro same
    have moved : ∀ r ≤ k, trace (0+p) r = trace (p+p) r := by
      intro r hr
      simp only [Nat.zero_add, add]
      by_cases eq : r = k
      · simpa [eq] using same
      · exact second r (by omega)
    exact bad ((common_shift 0 p p k).mp moved k (Nat.le_refl _))
  intro r bound
  by_cases eq : r = k
  · subst r
    exact agree_after_two_flips bad flip
  · exact (early r (by omega)).trans (second r (by omega))

/-- Doubling any eastern displacement strictly delays its first discrepancy. -/
theorem firstMismatch_double_strict (p : ℕ) (positive : 0 < p) :
    firstMismatch p positive < firstMismatch (2*p) (by omega) := by
  have good := agree_through_doubled p (firstMismatch p positive)
    (firstMismatch_min p positive) (firstMismatch_spec p positive)
  by_contra! early
  exact firstMismatch_spec (2*p) (by omega) (good _ early)

end W51.EasternFirstArrival
