import HookContentCandidates

/-!
# The upper boundary for a later forward path

A horizontal edge of an old backward path supplies a strict numerical
barrier in the square immediately above it. A forward slide starting above
this boundary can stop or move right there, and cannot cross down.
-/

namespace TableauFleet

def HCCeiling (s : Finset Cell) (original : HCGrid) (minCol : ℕ) (limit : ℕ → ℕ) : Prop :=
  Monotone limit ∧ ∀ c ∈ s, minCol ≤ c.2 → c.1 = limit c.2 → hcDown c ∈ s →
    hcRight c ∈ s ∧ original (hcRight c) + 1 < original (hcDown c)

private theorem hcFwd_down_forbidden (v x y : ℤ) (gap : x+1 < y) :
    hcForwardChoice v (some x) (some y) ≠ .down := by
  by_cases stop : v ≤ x ∧ v < y <;> simp [hcForwardChoice, stop, gap]

private theorem hcEdge_preserves_future (base t : HCGrid) (a b : Cell)
    (d : ℤ) (hn : a ≠ b) (progress : hcRank a < hcRank b)
    (future : ∀ z, hcRank a < hcRank z → t z = base z) :
    ∀ z, hcRank b < hcRank z → (hcSlideEdge a b hn d t) z = base z := by
  intro z hz
  have na : z ≠ a := by
    intro eq; subst z; omega
  have nb : z ≠ b := by
    intro eq; subst z; omega
  simpa [hcSlideEdge, na, nb] using future z (progress.trans hz)

/-- This theorem holds for every fuel, so it bounds every visited cell of
the actual forward path. The static comparison grid remains valid because
all comparisons use cells strictly ahead of the current row-plus-column
rank. -/
theorem hcForwardWalk_under_ceiling (s : Finset Cell) (original : HCGrid)
    (minCol : ℕ) (limit : ℕ → ℕ) (bound : HCCeiling s original minCol limit) (fuel : ℕ) (t : HCGrid)
    (a : Cell) (ha : a ∈ s) (col : minCol ≤ a.2) (start : a.1 ≤ limit a.2)
    (future : ∀ z, hcRank a < hcRank z → t z = original z) :
    let last := (hcForwardWalk s fuel t a).2
    last.1 ≤ limit last.2 := by
  induction fuel generalizing t a with
  | zero => exact start
  | succ n ih =>
    have east : hcRank a < hcRank (hcRight a) := by simp [hcRank, hcRight]
    have south : hcRank a < hcRank (hcDown a) := by simp [hcRank, hcDown]; omega
    cases ch : hcForwardChoice (t a) (hcRead s t (hcRight a)) (hcRead s t (hcDown a)) with
    | stop => simpa only [hcForwardWalk, ch] using start
    | right =>
      have hr := hcRightSupported s t a ch
      have pos : (hcRight a).1 ≤ limit (hcRight a).2 :=
        start.trans (bound.1 (Nat.le_succ a.2))
      simp only [hcForwardWalk, ch]
      exact ih _ _ hr (col.trans (Nat.le_succ _)) pos (hcEdge_preserves_future _ _ _ _ _ _ east future)
    | down =>
      have hd := hcDownSupported s t a ch
      have strict : a.1 < limit a.2 := by
        by_contra! no
        have wall : a.1 = limit a.2 := by omega
        obtain ⟨hr, gap⟩ := bound.2 a ha col wall hd
        have rd : hcRead s t (hcRight a) = some (original (hcRight a)) := by
          simp [hcRead, hr, future _ east]
        have dd : hcRead s t (hcDown a) = some (original (hcDown a)) := by
          simp [hcRead, hd, future _ south]
        exact (hcFwd_down_forbidden (t a) _ _ gap) (by simpa only [rd,dd] using ch)
      have pos : (hcDown a).1 ≤ limit (hcDown a).2 := strict
      simp only [hcForwardWalk, ch]
      exact ih _ _ hd col pos (hcEdge_preserves_future _ _ _ _ _ _ south future)

/-- The modified backward rule on an old horizontal edge supplies the
strict forward barrier in the adjoining square. -/
theorem hcWall_from_backward_left (left upper : ℤ)
    (ch : hcBackwardChoice (some left) (some upper) = .right) : upper + 1 < left := by
  by_contra! no
  have nw : ¬ left - 1 > upper := by omega
  simp [hcBackwardChoice, nw] at ch

/-- A horizontal step of an earlier forward path raises its old right
entry. Strict column increase then gives the wall for the next insertion. -/
theorem hcWall_from_forward_right (x upper : ℤ) (column : upper < x) :
    upper + 1 < x + 1 := by omega

end TableauFleet
