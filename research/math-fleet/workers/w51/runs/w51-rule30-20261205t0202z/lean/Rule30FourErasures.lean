import Rule30FrozenCorrection

/-! Full Rule 30 center-lag criterion with four positive dyadic parity
observations and a finite, scale-independent correction table for each lag. -/

namespace W51.FrozenCorrection

open W51.WestEdgeReadout

/-- The two erasures of duration 2^h started at adjacent times on one
true right-moving diagonal. Each erasure is computed in the west chart. -/
def observation (t h : ℕ) : Bool :=
  xor (erasure (t : ℤ) (t - 2^h) h) (erasure (t : ℤ) (t - 2^h + 1) h)

private theorem observed (t h : ℕ) (positive : 0 < h) :
    observation t h = report t h := (report_erasures t h positive).symm

/-- For lag p the nonzero-eligible table indices are strictly below p. -/
def tableCorrection (t p h : ℕ) : Bool :=
  if t + p < 2 * 2^h then false else fixedBit (t + p - 2 * 2^h)

theorem correction_eq_table (t p h : ℕ) (lower : 2^h ≤ t)
    (upper : t < 2 * 2^h) (large : p - 1 ≤ h) :
    correction t p h = tableCorrection t p h := by
  by_cases inside : t + p < 2 * 2^h
  · rw [tableCorrection, if_pos inside]
    exact correction_interior t p h inside lower
  · let b := 2 * 2^h - t
    have positive : 1 ≤ b := by dsimp [b]; omega
    have fits : b ≤ p := by dsimp [b]; omega
    have recovers : 2 * 2^h - b = t := by dsimp [b]; omega
    have index : p - b = t + p - 2 * 2^h := by dsimp [b]; omega
    have frozen := correction_frozen p b h positive fits large
    rw [recovers, index] at frozen
    rw [tableCorrection, if_neg inside]
    exact frozen

/-- On every sufficiently high dyadic block, this exact test compares four
observations of the same length against a correction drawn from the fixed
table of the lag. -/
theorem lag_iff_table (t p h : ℕ) (positive : 0 < h)
    (lower : 2^h ≤ t) (upper : t < 2 * 2^h) (large : p - 1 ≤ h) :
    (Rule30.centerColumn (t + p) ≠ Rule30.centerColumn t) ↔
      xor (observation t h) (observation (t + p) h) ≠ tableCorrection t p h := by
  rw [observed t h positive, observed (t + p) h positive,
    ← correction_eq_table t p h lower upper large]
  exact lag_iff t p h lower upper

/-- An exact root criterion with no separate unbounded correction
observations. For every proposed onset and lag there must be a true
disagreement between the four-erasure parity and its finite table. -/
theorem root_iff_four_erasures :
    (type_of% @Rule30.centerColumn_not_eventually_periodic) ↔
      ∀ p : ℕ, 0 < p → ∀ N : ℕ, ∃ t h : ℕ,
        N ≤ t ∧ 0 < h ∧ p - 1 ≤ h ∧ 2^h ≤ t ∧ t < 2 * 2^h ∧
        xor (observation t h) (observation (t + p) h) ≠ tableCorrection t p h := by
  constructor
  · intro root p hp N
    let cutoff := max 1 (p - 1)
    obtain ⟨t, h, late, lo, hi, bad⟩ :=
      root_iff_dyadic_lag.mp root p hp (max N (2^cutoff))
    have age : 2^cutoff ≤ t := (Nat.le_max_right _ _).trans late
    have exponent : cutoff ≤ h := by
      by_contra! short
      have growth : 2^(h+1) ≤ 2^cutoff :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.pow_succ] at growth
      omega
    have positive : 0 < h := by
      have one : 1 ≤ cutoff := Nat.le_max_left _ _
      omega
    have large : p - 1 ≤ h := (Nat.le_max_right _ _).trans exponent
    have actual := (lag_iff t p h lo hi).mpr bad
    exact ⟨t, h, (Nat.le_max_left _ _).trans late, positive, large, lo, hi,
      (lag_iff_table t p h positive lo hi large).mp actual⟩
  · rintro measurements ⟨p, hp, N, clock⟩
    obtain ⟨t, h, late, positive, large, lo, hi, bad⟩ := measurements p hp N
    exact (lag_iff_table t p h positive lo hi large).mpr bad (clock t late)

end W51.FrozenCorrection
