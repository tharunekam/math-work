prelude
import WitegCapacityValue
import WitegAllocatedMass

namespace WitegForest

open WitegRefinedPrices WitegTagCancellation

/-- The per-tag multiplier in dispatch bounds the actual pending abundance
after accounting for the terminal donors. -/
theorem pending_le_capacity (c : Config) (stripped : Nat → Nat) {tags pending : List Nat}
    {L z : Nat} (hL : 2 ≤ L) (evenL : L % 2 = 0) (hw : 2 ≤ c.w)
    (distinct : (tags ++ pending).Nodup) (sizes : ∀ q ∈ tags ++ pending, 2 ≤ q)
    (prime : ∀ q ∈ tags ++ pending, ∀ d, d ∣ q → d = 1 ∨ d = q)
    (ledger : (pending.map stripped).prod ∣ tags.prod * pending.prod)
    (ground : ∀ p ∈ pending, L ≤ p ∧ WitegDonorFilter.permitted c.w p = true ∧
      ∃ k i j : Nat, 0 < k ∧ (c.w^i * (z^j * stripped p)) % 2 = 1 ∧
        p+1 = 2^k * (c.w^i * (z^j * stripped p)) ∧ (0 < j → min L c.Z ≤ z)) :
    product (fun p => ratio (max 2 p)) pending ≤ Fraction.value (capacity c L tags) *
      product (fun p => if stripped p = 1 then cap (max 2 p) else 1) pending := by
  rw [capacity_value c hL (fun q hq => Nat.lt_of_lt_of_le (by decide : 0 < 2)
    (sizes q (List.mem_append_left _ hq)))]
  exact WitegAllocatedMass.residual_abundance stripped hL evenL hw distinct sizes prime ledger ground

end WitegForest
