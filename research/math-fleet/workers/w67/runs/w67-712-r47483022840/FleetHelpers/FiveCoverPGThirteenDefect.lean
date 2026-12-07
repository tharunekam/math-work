import Mathlib

/-! Conditional thirteen-defect cap budget transfer. The three finite
corner exclusions are explicit assumptions, not kernel-registered searches. -/
namespace FleetHelpers.FiveCoverPGThirteenDefect

theorem high_extra_corners (e p total : ℕ)
    (hcount : total + 13 = 52 + e + p)
    (hsmall : total ≤ 69)
    (hinc : 234 ≤ 4 * e + 18 * p) (he : 18 < e) :
    (e = 21 ∧ p ≤ 9) ∨ (e = 20 ∧ p ≤ 10) ∨ (e = 19 ∧ p ≤ 11) := by
  omega

theorem thirteen_budget {α : Type*} [DecidableEq α]
    (caps links extras : Finset (Finset α)) (total : ℕ)
    (hcount : total + 13 = 52 + extras.card + links.card)
    (hsmall : total ≤ 69)
    (hinc : 234 ≤ 4 * extras.card + 18 * links.card)
    (hcover : ∀ q ∈ caps,
      (∃ p ∈ links, p ⊆ q) ∨ (∃ t ∈ extras, t ⊆ q))
    (h9 : links.card ≤ 9 → extras.card ≤ 21 →
      ¬ (∀ q ∈ caps,
        (∃ p ∈ links, p ⊆ q) ∨ (∃ t ∈ extras, t ⊆ q)))
    (h10 : links.card ≤ 10 → extras.card ≤ 20 →
      ¬ (∀ q ∈ caps,
        (∃ p ∈ links, p ⊆ q) ∨ (∃ t ∈ extras, t ⊆ q)))
    (h11 : links.card ≤ 11 → extras.card ≤ 19 →
      ¬ (∀ q ∈ caps,
        (∃ p ∈ links, p ⊆ q) ∨ (∃ t ∈ extras, t ⊆ q))) :
    extras.card ≤ 18 := by
  by_contra hn
  have he : 18 < extras.card := by omega
  rcases high_extra_corners extras.card links.card total hcount hsmall hinc he with
    h | h | h
  · exact h9 h.2 (by omega) hcover
  · exact h10 h.2 (by omega) hcover
  · exact h11 h.2 (by omega) hcover

end FleetHelpers.FiveCoverPGThirteenDefect
