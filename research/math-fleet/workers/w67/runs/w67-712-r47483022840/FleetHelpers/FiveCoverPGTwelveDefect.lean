import Mathlib

/-! Arithmetic transfer of twelve-defect PG cap exclusions. Geometry remains
an explicit hypothesis, not a root proof. -/
namespace FleetHelpers.FiveCoverPGTwelveDefect

theorem high_extra_corners (e p total : ℕ)
    (hcount : total + 12 = 52 + e + p)
    (hsmall : total ≤ 69)
    (hinc : 234 ≤ 4 * e + 18 * p) (he : 17 < e) :
    (e = 20 ∧ p ≤ 9) ∨ (e = 19 ∧ p ≤ 10) ∨ (e = 18 ∧ p ≤ 11) := by
  omega

theorem twelve_budget {α : Type*} [DecidableEq α]
    (caps links extras : Finset (Finset α)) (total : ℕ)
    (hcount : total + 12 = 52 + extras.card + links.card)
    (hsmall : total ≤ 69)
    (hinc : 234 ≤ 4 * extras.card + 18 * links.card)
    (hcover : ∀ q ∈ caps,
      (∃ p ∈ links, p ⊆ q) ∨ (∃ t ∈ extras, t ⊆ q))
    (h9 : links.card ≤ 9 → extras.card ≤ 20 →
      ¬ (∀ q ∈ caps,
        (∃ p ∈ links, p ⊆ q) ∨ (∃ t ∈ extras, t ⊆ q)))
    (h10 : links.card ≤ 10 → extras.card ≤ 19 →
      ¬ (∀ q ∈ caps,
        (∃ p ∈ links, p ⊆ q) ∨ (∃ t ∈ extras, t ⊆ q)))
    (h11 : links.card ≤ 11 → extras.card ≤ 18 →
      ¬ (∀ q ∈ caps,
        (∃ p ∈ links, p ⊆ q) ∨ (∃ t ∈ extras, t ⊆ q))) :
    extras.card ≤ 17 := by
  by_contra hn
  have he : 17 < extras.card := by omega
  rcases high_extra_corners extras.card links.card total hcount hsmall hinc he with
    h | h | h
  · exact h9 h.2 (by omega) hcover
  · exact h10 h.2 (by omega) hcover
  · exact h11 h.2 (by omega) hcover

/-- The gain-four prune: no more than g selected triples contribute four
caps, and all the remaining selected triples contribute at most three.
The two incidence bounds are supplied by the finite geometry. -/
theorem gain_four_prune (residual n four g : ℕ)
    (hfour : four ≤ n) (hg : four ≤ g)
    (hinc : residual ≤ 3 * n + four) :
    residual ≤ 3 * n + min n g := by
  omega

end FleetHelpers.FiveCoverPGTwelveDefect
