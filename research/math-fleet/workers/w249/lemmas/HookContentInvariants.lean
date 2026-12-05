import HookContentAlgorithm

/-! # Geometry, termination and distinguished-entry invariants of HC forward sliding -/

namespace TableauFleet

theorem hcSlideEdge_target {ι : Type*} [DecidableEq ι] (a b : ι) (hne : a ≠ b)
    (d : ℤ) (t : ι → ℤ) : hcSlideEdge a b hne d t b = t a := by
  simp [hcSlideEdge, Ne.symm hne]

private theorem hcRightSupported (s : Finset Cell) (t : HCGrid) (c : Cell)
    (h : hcForwardChoice (t c) (hcRead s t (hcRight c)) (hcRead s t (hcDown c)) = .right) :
    hcRight c ∈ s := by
  by_contra bad
  have hr : hcRead s t (hcRight c) = none := by simp [hcRead, bad]
  rw [hr] at h
  cases hy : hcRead s t (hcDown c) with
  | none => simp [hy, hcForwardChoice] at h
  | some y =>
    by_cases csmall : t c < y <;> simp [hy, hcForwardChoice, csmall] at h

private theorem hcDownSupported (s : Finset Cell) (t : HCGrid) (c : Cell)
    (h : hcForwardChoice (t c) (hcRead s t (hcRight c)) (hcRead s t (hcDown c)) = .down) :
    hcDown c ∈ s := by
  by_contra bad
  have hd : hcRead s t (hcDown c) = none := by simp [hcRead, bad]
  rw [hd] at h
  cases hx : hcRead s t (hcRight c) with
  | none => simp [hx, hcForwardChoice] at h
  | some x =>
    by_cases csmall : t c ≤ x <;> simp [hx, hcForwardChoice, csmall] at h

/-- For every amount of available fuel the distinguished entry remains in the
diagram and travels weakly southeast, without changing its integer value. -/
theorem hcWalk_preserves (s : Finset Cell) (fuel : ℕ) (t : HCGrid) (c : Cell) (hc : c ∈ s) :
    let result := hcForwardWalk s fuel t c
    result.2 ∈ s ∧ c.1 ≤ result.2.1 ∧ c.2 ≤ result.2.2 ∧ result.1 result.2 = t c := by
  induction fuel generalizing t c with
  | zero => exact ⟨hc, le_rfl, le_rfl, rfl⟩
  | succ n ih =>
    cases ch : hcForwardChoice (t c) (hcRead s t (hcRight c)) (hcRead s t (hcDown c)) with
    | stop => simpa only [hcForwardWalk, ch] using
        (show c ∈ s ∧ c.1 ≤ c.1 ∧ c.2 ≤ c.2 ∧ t c = t c from ⟨hc, le_rfl, le_rfl, rfl⟩)
    | right =>
      simp only [hcForwardWalk, ch]
      obtain ⟨hm, hv, hh, hx⟩ := ih (hcSlideEdge c (hcRight c) (hc_ne_right c) 1 t)
        (hcRight c) (hcRightSupported s t c ch)
      exact ⟨hm, hv, (Nat.le_succ c.2).trans hh,
        hx.trans (hcSlideEdge_target _ _ _ _ _)⟩
    | down =>
      simp only [hcForwardWalk, ch]
      obtain ⟨hm, hv, hh, hx⟩ := ih (hcSlideEdge c (hcDown c) (hc_ne_down c) (-1) t)
        (hcDown c) (hcDownSupported s t c ch)
      exact ⟨hm, (Nat.le_succ c.1).trans hv, hh,
        hx.trans (hcSlideEdge_target _ _ _ _ _)⟩

def hcSettled (s : Finset Cell) (result : HCGrid × Cell) : Prop :=
  hcForwardChoice (result.1 result.2)
    (hcRead s result.1 (hcRight result.2)) (hcRead s result.1 (hcDown result.2)) = .stop

/-- The forward loop stops on its order test before its explicit fuel bound.
This argument uses only strict growth of row plus column at each actual move. -/
theorem hcWalk_stops_of_room (s : Finset Cell) (fuel : ℕ) (t : HCGrid) (c : Cell)
    (hc : c ∈ s) (room : s.sup hcRank < hcRank c + fuel) :
    hcSettled s (hcForwardWalk s fuel t c) := by
  induction fuel generalizing t c with
  | zero =>
    have ht : hcRank c ≤ s.sup hcRank := Finset.le_sup hc
    omega
  | succ n ih =>
    cases ch : hcForwardChoice (t c) (hcRead s t (hcRight c)) (hcRead s t (hcDown c)) with
    | stop => simpa only [hcForwardWalk, ch, hcSettled] using ch
    | right =>
      simp only [hcForwardWalk, ch]
      apply ih _ _ (hcRightSupported s t c ch)
      change s.sup hcRank < c.1 + (c.2 + 1) + n
      change s.sup hcRank < c.1 + c.2 + (n+1) at room
      omega
    | down =>
      simp only [hcForwardWalk, ch]
      apply ih _ _ (hcDownSupported s t c ch)
      change s.sup hcRank < c.1 + 1 + c.2 + n
      change s.sup hcRank < c.1 + c.2 + (n+1) at room
      omega

theorem hcWalk_stops (s : Finset Cell) (t : HCGrid) (c : Cell) (hc : c ∈ s) :
    hcSettled s (hcForwardWalk s (hcFuel s) t c) := by
  apply hcWalk_stops_of_room _ _ _ _ hc
  unfold hcFuel
  omega

end TableauFleet
