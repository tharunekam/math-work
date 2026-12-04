import Mathlib

/- Requires LinearDirectSemantics and Witness.nonpure_exact_linear_product
   from CoarseSumSemantics, together with TerminalWindowErase. -/

open scoped BigOperators Classical

namespace FleetCertificate

/-- The cap for one whole window may use a common lower bound for token
    sizes, even when a selected subset exhausts the smallest original token. -/
theorem linearChecks_common_min (composite : ℕ → Bool) (s : State) (m : ℕ)
    (primes : ∀ q ∈ s.tokens, q.Prime) (large : 3 < s.lower)
    (lower : ∀ q ∈ s.tokens, m ≤ q) :
    linearChecks composite s m (linearIncrement composite s.lower m) = true := by
  let W := linearIncrement composite s.lower m
  apply linear_all_intro
  intro q hq
  let first := dyadicFloor composite q s.lower
  let L := linearLower s.lower m q
  have base : s.lower ≤ L := le_max_left _ _
  have den : 0 < L-1 := by omega
  have pad : roundedCharge composite first - scale ≤ W q := le_max_left _ _
  have price : roundedCharge composite first ≤ scale + W q := by omega
  have first_check := roundedCharge_checked_of_le composite first (scale + W q)
    (dyadicFloor_one_lt_of_token composite q s.lower (primes q hq)) price
  have half : ceilDiv scale (L-1) ≤ W q := le_max_right _ _
  have cover := (ceilDiv_cover scale (L-1) den).trans (Nat.mul_le_mul_right (L-1) half)
  have checked : (decide (m ≤ q) && chargeCheck composite first (scale + W q) &&
      decide (scale ≤ W q * (L-1))) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨decide_eq_true (lower q hq), first_check⟩, decide_eq_true cover⟩
  exact checked

/- A genuine witness strictly requires less than the state-independent
    pure price times the exact multiplicative price of its token budget. -/
set_option maxRecDepth 4000 in
theorem Witness.need_lt_common_price {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (small : smallPureCheck composite = true) (m : ℕ) (lower : ∀ q ∈ s.tokens, m ≤ q) :
    s.need < FleetSeparableTokenBound.primeWeight
        (linearWeight (linearIncrement composite s.lower m)) s.budget *
      ((roundedPure composite s.lower : ℚ) / scale) := by
  classical
  let W := linearIncrement composite s.lower m
  let P := w.terminals.filter (fun r => ∃ a : ℕ, r + 1 = 2 ^ a)
  let Q := w.terminals \ P
  have sub : P ⊆ w.terminals := Finset.filter_subset _ _
  have Qeq : Q = w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a) := by
    ext r
    constructor
    · intro h
      obtain ⟨inside,outside⟩ := Finset.mem_sdiff.mp h
      exact Finset.mem_filter.mpr ⟨inside,fun a => outside (Finset.mem_filter.mpr ⟨inside,a⟩)⟩
    · intro h
      obtain ⟨inside,impure⟩ := Finset.mem_filter.mp h
      exact Finset.mem_sdiff.mpr ⟨inside,fun hp => impure (Finset.mem_filter.mp hp).2⟩
  have part : (∏ r ∈ Q, refinedCharge composite r) ≤ (s.tokens.map (linearWeight W)).prod := by
    rw [Qeq]
    exact w.nonpure_exact_linear_product composite sound m W
      (linearChecks_common_min composite s m w.token_primes w.lower_large lower)
  have pc : (∏ r ∈ P, refinedCharge composite r) ≤
      (roundedPure composite s.lower : ℚ) / scale :=
    pure_refined_product_bound composite sound P s.lower
      (fun r hr => (w.primes_three r (w.terminals_subset (sub hr))).1)
      (fun r hr => (w.primes_three r (w.terminals_subset (sub hr))).2)
      (fun r hr => (w.support_primes r (w.terminals_subset (sub hr))).2)
      (fun _ hr => (Finset.mem_filter.mp hr).2) small
      (purePriceChecks_by_construction composite s.lower)
  have token_eq := FleetSeparableTokenBound.primeWeight_eq_of_prime_tokens
    (linearWeight W) s.tokens s.budget rfl w.token_primes
  have nonneg : 0 ≤ (s.tokens.map (linearWeight W)).prod := by
    rw [← token_eq]
    exact zero_le_one.trans (FleetSeparableTokenBound.primeWeight_one_le
      (linearWeight W) (linearWeight_one_le W) s.budget)
  apply (w.need_lt_refined_terminals composite sound).trans_le
  rw [← Finset.prod_sdiff sub,token_eq]
  apply mul_le_mul part pc
  · exact Finset.prod_nonneg (fun r hr => refinedCharge_nonneg composite r (by
      have := (w.primes_three r (w.terminals_subset (sub hr))).2
      omega))
  · exact nonneg

end FleetCertificate
