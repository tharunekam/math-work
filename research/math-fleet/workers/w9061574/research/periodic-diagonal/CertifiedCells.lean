import FiniteBaseCount
import IndependentPhases

namespace Erdos203Work.PeriodicDiagonal

private theorem old_cell (r : AffineFiber) {k l i j : ℕ}
    (hv : r.Valid fourthModulus fourthResidue) (hd : r.n ∣ 720)
    (hk : k ≡ i [MOD 720]) (hl : l ≡ j [MOD 720]) (hh : r.Hit i j) :
    Protected certModulus certResidue (2 ^ k * 3 ^ l) := by
  have he := ((Nat.ModEq.of_dvd hd hk).mul_left r.a).add ((Nat.ModEq.of_dvd hd hl).mul_left r.b)
  exact (r.protected_of_hit hv (he.trans hh)).transfer (by decide) (by decide) (by decide)

private theorem old_cells {k l i j : ℕ}
    (hk : k ≡ i [MOD 720]) (hl : l ≡ j [MOD 720]) (hh : baseHit i j = true) :
    Protected certModulus certResidue (2 ^ k * 3 ^ l) := by
  simp only [baseHit, Bool.or_eq_true, beq_iff_eq, or_assoc] at hh
  rcases hh with h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact old_cell (fifteen 0) (fifteen_valid_fourth 0) (by decide) hk hl h
  · exact old_cell (fifteen 1) (fifteen_valid_fourth 1) (by decide) hk hl h
  · exact old_cell (fifteen 2) (fifteen_valid_fourth 2) (by decide) hk hl h
  · exact old_cell (fifteen 4) (fifteen_valid_fourth 4) (by decide) hk hl h
  · exact old_cell (fifteen 7) (fifteen_valid_fourth 7) (by decide) hk hl h
  · exact old_cell (fifteen 8) (fifteen_valid_fourth 8) (by decide) hk hl h
  · exact old_cell (fifteen 9) (fifteen_valid_fourth 9) (by decide) hk hl h
  · exact old_cell (fifteen 10) (fifteen_valid_fourth 10) (by decide) hk hl h
  · exact old_cell (fifteen 13) (fifteen_valid_fourth 13) (by decide) hk hl h
  · exact old_cell (fourthExtras 0) (fourth_extras_valid 0) (by decide) hk hl h
  · exact old_cell (fourthExtras 1) (fourth_extras_valid 1) (by decide) hk hl h
  · exact old_cell (fourthExtras 3) (fourth_extras_valid 3) (by decide) hk hl h
  · exact old_cell (fourthExtras 4) (fourth_extras_valid 4) (by decide) hk hl h

/-- Every accepted base-and-CRT code has a proper divisor for the same fixed residue. -/
theorem certified_cell {k l i j t : ℕ}
    (hk : k ≡ i [MOD 720]) (hl : l ≡ j [MOD 720]) (ht : k+19*l ≡ t [MOD 253])
    (hit : (baseHit i j || extraHit t) = true) :
    Protected certModulus certResidue (2 ^ k * 3 ^ l) := by
  rw [Bool.or_eq_true] at hit
  rcases hit with h | h
  · exact old_cells hk hl h
  · exact extra_cells ht h

theorem certified_nonprime {k l i j t : ℕ}
    (hk : k ≡ i [MOD 720]) (hl : l ≡ j [MOD 720]) (ht : k+19*l ≡ t [MOD 253])
    (hit : (baseHit i j || extraHit t) = true) : ¬ (2 ^ k * 3 ^ l * certResidue + 1).Prime :=
  (certified_cell hk hl ht hit).nonprime (by positivity)


end Erdos203Work.PeriodicDiagonal
