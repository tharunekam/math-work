import HookContentInvariants

/-! # Candidate coordinates before and after recording a forward path -/

namespace TableauFleet

def hcCandidateCell (col row : ℕ) (offset : ℤ) : Cell :=
  (row, col + (-offset).toNat)

/-- The newly written mark in the endpoint row encodes the exact endpoint
of the actual walk, including a walk of length zero. -/
theorem hcInsert_marks_endpoint (shape : YoungDiagram) (t h : HCGrid) (pivot : Cell)
    (hp : pivot ∈ shape.cells) :
    let endpoint := (hcForwardWalk shape.cells (hcFuel shape.cells) t pivot).2
    let marker : Cell := (endpoint.1, pivot.2)
    let out := (hcInsert shape.cells (t,h) pivot).2
    marker ∈ shape.cells ∧ pivot.1 ≤ marker.1 ∧ out marker ≤ 0 ∧
      hcCandidateCell pivot.2 marker.1 (out marker) = endpoint := by
  let endpoint := (hcForwardWalk shape.cells (hcFuel shape.cells) t pivot).2
  obtain ⟨hm, hi, hj, _⟩ := hcWalk_preserves shape.cells (hcFuel shape.cells) t pivot hp
  change pivot.1 ≤ endpoint.1 at hi
  change pivot.2 ≤ endpoint.2 at hj
  have markCell : (endpoint.1, pivot.2) ∈ shape.cells :=
    shape.up_left_mem (le_refl _) hj hm
  have markValue : (hcInsert shape.cells (t,h) pivot).2 (endpoint.1,pivot.2) =
      -((endpoint.2 : ℤ) - pivot.2) := by
    change (if pivot.2 = pivot.2 then
      hcRecord pivot.1 endpoint.1 ((endpoint.2 : ℤ) - pivot.2)
        (fun r => h (r,pivot.2)) endpoint.1 else h (endpoint.1,pivot.2)) = _
    simp [hcRecord, hi]
  change (endpoint.1,pivot.2) ∈ shape.cells ∧ pivot.1 ≤ endpoint.1 ∧
      (hcInsert shape.cells (t,h) pivot).2 (endpoint.1,pivot.2) ≤ 0 ∧
      hcCandidateCell pivot.2 endpoint.1
        ((hcInsert shape.cells (t,h) pivot).2 (endpoint.1,pivot.2)) = endpoint
  rw [markValue]
  refine ⟨markCell, hi, by omega, ?_⟩
  apply Prod.ext
  · rfl
  · change pivot.2 + (- -((endpoint.2 : ℤ) - pivot.2)).toNat = endpoint.2
    omega

/-- Markers below the new endpoint do not change. -/
theorem hcCandidate_below (first last col row : ℕ) (d : ℤ) (h : ℕ → ℤ)
    (below : last < row) :
    hcRecord first last d h row = h row ∧
      hcCandidateCell col row (hcRecord first last d h row) = hcCandidateCell col row (h row) := by
  have out : ¬(first ≤ row ∧ row ≤ last) := by omega
  simp [hcRecord, out]

/-- Each surviving mark above the endpoint came from a strictly negative
old mark, one row lower and one column farther right. -/
theorem hcCandidate_shift (first last col row : ℕ) (d : ℤ) (h : ℕ → ℤ)
    (lo : first ≤ row) (hi : row < last)
    (candidate : hcRecord first last d h row ≤ 0) :
    h (row + 1) < 0 ∧
      hcDown (hcRight (hcCandidateCell col row (hcRecord first last d h row))) =
        hcCandidateCell col (row+1) (h (row+1)) := by
  have inside : first ≤ row ∧ row ≤ last := ⟨lo, hi.le⟩
  have changed : hcRecord first last d h row = h (row+1) + 1 := by
    simp [hcRecord, inside, Nat.ne_of_lt hi]
  rw [changed] at candidate ⊢
  constructor
  · omega
  · apply Prod.ext
    · rfl
    · change col + (-(h (row+1) + 1)).toNat + 1 = col + (-(h (row+1))).toNat
      omega

/-- At the start of a fresh column the only initially eligible row is the
bottom row, so a successful endpoint needs no path comparison there. -/
theorem hcCandidate_bottomRow (s : Finset Cell) (pivot origin : Cell)
    (hcol : origin.2 = pivot.2) (hrow : pivot.1 ≤ origin.1)
    (hbot : ∀ x ∈ s, x.2 = pivot.2 → x.1 ≤ pivot.1) (ho : origin ∈ s) :
    origin = pivot := by
  have upper := hbot origin ho hcol
  exact Prod.ext (by omega) hcol

end TableauFleet
