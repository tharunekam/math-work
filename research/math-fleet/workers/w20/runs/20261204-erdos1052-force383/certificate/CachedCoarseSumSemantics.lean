import Mathlib

/- UNCOMPILED. Requires CertificateCachedCoarseSum, the verified shared-price
query API, and CoarseSumSemanticsV3 in place of the older CoarseSumSemantics.
Cache soundness is used only on hits; misses use the universal coarse price. -/
namespace FleetCertificate.SharedPrice

theorem cacheCoarseChecks (bad : ℕ → Bool) (t : PriceTree) (valid : treeValid bad t = true)
    (s : State) (primes : ∀ q ∈ s.tokens, q.Prime) (large : 3 < s.lower) :
    linearChecks bad s (linearMinimum s.tokens)
      (cacheCoarseIncrement bad t s.lower (linearMinimum s.tokens)) = true := by
  let m := linearMinimum s.tokens
  let W := cacheCoarseIncrement bad t s.lower m
  apply linear_all_intro
  intro q hq
  let r := dyadicFloor bad q s.lower
  let L := linearLower s.lower m q
  have rlarge : 1 < r := dyadicFloor_one_lt_of_token bad q s.lower (primes q hq)
  have Lge : s.lower ≤ L := le_max_left _ _
  have Lden : 0 < L - 1 := by omega
  have halfWeight : ceilDiv scale (L - 1) ≤ W q := le_max_right _ _
  have half := (ceilDiv_cover scale (L - 1) Lden).trans
    (Nat.mul_le_mul_right (L - 1) halfWeight)
  have price : chargeCheck bad r (scale + W q) = true := by
    cases hit : query q s.lower t with
    | none =>
      have first : ceilDiv (2 * scale) (r - 1) ≤ W q := by
        change _ ≤ cacheCoarseIncrement bad t s.lower m q
        unfold cacheCoarseIncrement
        rw [hit]
        exact le_max_left _ _
      have den : 0 < r - 1 := by omega
      exact coarseSum_price bad r (W q) rlarge
        ((ceilDiv_cover (2 * scale) (r - 1) den).trans (Nat.mul_le_mul_right (r - 1) first))
    | some v =>
      have exactPrice : roundedCharge bad r = v := query_ok bad q s.lower v t valid hit
      have first : v - scale ≤ W q := by
        change _ ≤ cacheCoarseIncrement bad t s.lower m q
        unfold cacheCoarseIncrement
        rw [hit]
        exact le_max_left _ _
      exact roundedCharge_checked_of_le bad r (scale + W q) rlarge (by omega)
  have row : (decide (m ≤ q) && chargeCheck bad r (scale + W q) &&
      decide (scale ≤ W q * (L - 1))) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨decide_eq_true (linearMinimum_le s.tokens q hq), price⟩, decide_eq_true half⟩
  exact row

theorem cacheCoarseSumLeaf_sound (bad : ℕ → Bool)
    (sound : ∀ n, bad n = true → ¬ n.Prime) (small : smallPureCheck bad = true)
    (t : PriceTree) (valid : treeValid bad t = true) (s : State)
    (accepted : cacheCoarseSumLeaf bad t s = true) : ¬ Counterexample s := by
  rintro ⟨w⟩
  exact w.false_of_checked_sum bad sound small (linearMinimum s.tokens)
    (cacheCoarseIncrement bad t s.lower (linearMinimum s.tokens))
    (cacheCoarseChecks bad t valid s w.token_primes w.lower_large)
    (of_decide_eq_true accepted)

end FleetCertificate.SharedPrice
