import E358A0bd.ShortCollisions

/-! Independently stated contracts for the E358 bounded-collision component.
Session sess-20261211-2244-a0bd. These retain the canonical prime-prefix blocks.
The unrestricted registered collision estimate remains open. -/

open Filter Finset
open Erdos358PrimeBlocks

namespace E358A0bdExpected

theorem separated_short_definition (x L : ℕ) :
    separatedShort x L = ((blocks x) ×ˢ (blocks x)).filter (fun q =>
      q.1.2 < q.2.1 ∧
      total q.1.1 + total q.2.2 = total q.1.2 + total q.2.1 ∧
      q.2.2 - q.2.1 ≤ L) := by
  rfl

theorem block_count :
    ∀ᶠ x : ℕ in atTop, (blocks x).card ≤ 8 * x :=
  blocks_eventually_le_eight_mul

theorem short_count (x L : ℕ) :
    (separatedShort x L).card ≤ ((L + 1) / 2) * (blocks x).card :=
  short_separated_card_le x L

theorem uniform_short_count :
    ∀ᶠ x : ℕ in atTop, ∀ L : ℕ,
      (separatedShort x L).card ≤ (8 * ((L + 1) / 2)) * x :=
  short_separated_eventually_linear

end E358A0bdExpected
