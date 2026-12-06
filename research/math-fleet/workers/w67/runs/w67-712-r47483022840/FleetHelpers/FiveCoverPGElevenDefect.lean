import Mathlib

/-! Arithmetic transfer of the three joint cap exclusions at eleven defects.
The finite geometric exclusions remain hypotheses. -/
namespace FleetHelpers.FiveCoverPGElevenDefect

/-- At eleven defects the incidence inequality leaves just three high-extra
corners, each with a small link budget. -/
theorem high_extra_corners (e p total : ℕ)
    (hcount : total + 11 = 52 + e + p)
    (hsmall : total ≤ 69)
    (hinc : 234 ≤ 4 * e + 18 * p) (he : 16 < e) :
    (e = 19 ∧ p ≤ 9) ∨ (e = 18 ∧ p ≤ 10) ∨ (e = 17 ∧ p ≤ 11) := by
  omega

/-- The three joint exclusions force the extra budget down to sixteen. -/
theorem eleven_budget {α : Type*} [DecidableEq α]
    (caps links extras : Finset (Finset α)) (total : ℕ)
    (hcount : total + 11 = 52 + extras.card + links.card)
    (hsmall : total ≤ 69)
    (hinc : 234 ≤ 4 * extras.card + 18 * links.card)
    (hcover : ∀ q ∈ caps,
      (∃ p ∈ links, p ⊆ q) ∨ (∃ t ∈ extras, t ⊆ q))
    (h9 : links.card ≤ 9 → extras.card ≤ 19 →
      ¬ (∀ q ∈ caps,
        (∃ p ∈ links, p ⊆ q) ∨ (∃ t ∈ extras, t ⊆ q)))
    (h10 : links.card ≤ 10 → extras.card ≤ 18 →
      ¬ (∀ q ∈ caps,
        (∃ p ∈ links, p ⊆ q) ∨ (∃ t ∈ extras, t ⊆ q)))
    (h11 : links.card ≤ 11 → extras.card ≤ 17 →
      ¬ (∀ q ∈ caps,
        (∃ p ∈ links, p ⊆ q) ∨ (∃ t ∈ extras, t ⊆ q))) :
    extras.card ≤ 16 := by
  by_contra hn
  have he : 16 < extras.card := by omega
  rcases high_extra_corners extras.card links.card total hcount hsmall hinc he with
    h | h | h
  · exact h9 h.2 (by omega) hcover
  · exact h10 h.2 (by omega) hcover
  · exact h11 h.2 (by omega) hcover

end FleetHelpers.FiveCoverPGElevenDefect
