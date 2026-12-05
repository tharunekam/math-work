import Rule30WestEdgeReadout

/-! Fixed western observation anchors for dyadic predecessors. -/

namespace W51.WestEdgeReadout

/-- At the b-th predecessor of twice the dyadic duration, both western
observation anchors are fixed as h varies. -/
def predecessor (b h : ℕ) : Bool :=
  xor (W51.WestClockPivots.whiteParity
      (W51.WestClockPivots.singleton (-(b : ℤ) - 2) 0) (2^h - b) (2^h))
    (W51.WestClockPivots.whiteParity
      (W51.WestClockPivots.singleton (-(b : ℤ)) 0) (2^h - b + 1) (2^h))

theorem predecessor_read (b h : ℕ) (positive : 0 < h)
    (nonzero : 0 < b) (fits : b ≤ 2^h) :
    predecessor b h = Rule30.centerColumn (2 * 2^h - b) := by
  let M := 2^h
  let t := 2 * M - b
  let s := M - b
  change b ≤ M at fits
  have low : M ≤ t := by dsimp [t]; omega
  have high : t < 2 * M := by dsimp [t]; omega
  have age : t - M = s := by dsimp [t, s]; omega
  have left : 2 * (s : ℤ) - (t : ℤ) - 2 = -(b : ℤ) - 2 := by
    dsimp [s, t]
    omega
  have rightAnchor : 2 * ((s + 1 : ℕ) : ℤ) - (t : ℤ) - 2 = -(b : ℤ) := by
    dsimp [s, t]
    omega
  have r := (report_erasures t h positive).symm.trans (read_center t h low high)
  change xor (erasure (t : ℤ) (t - M) h) (erasure (t : ℤ) (t - M + 1) h) =
    Rule30.centerColumn t at r
  rw [age] at r
  unfold predecessor
  simpa only [erasure, left, rightAnchor] using r

/-- A fixed pair of western anchor observations can suffice for each lag:
a cofinal disagreement on dyadic scales forces the actual root. -/
theorem root_of_fixed_predecessors
    (separates : ∀ p : ℕ, 0 < p → ∃ b : ℕ, p < b ∧ ∀ N : ℕ,
      ∃ h : ℕ, 0 < h ∧ b ≤ 2^h ∧ N ≤ 2 * 2^h - b ∧
        predecessor (b - p) h ≠ predecessor b h) :
    (type_of% @Rule30.centerColumn_not_eventually_periodic) := by
  rintro ⟨p, pos, N, clock⟩
  obtain ⟨b, bound, measurements⟩ := separates p pos
  obtain ⟨h, hpos, fits, late, different⟩ := measurements N
  rw [predecessor_read (b - p) h hpos (by omega) (by omega),
    predecessor_read b h hpos (by omega) fits,
    show 2 * 2^h - (b - p) = (2 * 2^h - b) + p by omega] at different
  exact different (clock _ late)

end W51.WestEdgeReadout
