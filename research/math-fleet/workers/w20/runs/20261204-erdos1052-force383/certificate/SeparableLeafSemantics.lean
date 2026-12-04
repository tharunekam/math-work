import Mathlib

/- UNCOMPILED SEMANTIC BRIDGE.
Requires CertificateSeparable, SeparableTokenBound, RoundedProduct,
ChargeSemantics, PureCapSemantics, and LeafSemantics. All numerical factor lists
are validated through their products and inherited token primality; the generic
primeFactorsList argument is never evaluated on a concrete large budget. -/
open scoped BigOperators Classical

namespace FleetCertificate

def separableWeight (W : ℕ → ℕ) (q : ℕ) : ℚ :=
  ((scale + W q : ℕ) : ℚ) / scale

theorem separableWeight_eq (W : ℕ → ℕ) (q : ℕ) :
    separableWeight W q = 1 + (W q : ℚ) / scale := by
  have nonzero : (scale : ℚ) ≠ 0 := by exact_mod_cast scale_positive.ne'
  simp only [separableWeight, Nat.cast_add, add_div, div_self nonzero]

theorem separableWeight_one_le (W : ℕ → ℕ) (q : ℕ) :
    1 ≤ separableWeight W q := by
  rw [separableWeight_eq]
  exact le_add_of_nonneg_right (by positivity)

theorem separableIncrement_sum (W : ℕ → ℕ) (qs : List ℕ) :
    (((qs.map W).sum : ℕ) : ℚ) / scale =
      (qs.map (fun q => (W q : ℚ) / scale)).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [add_div, ih]

/-- The independent additive row check pays the rounded charge using the
    prime-token product, without executable factorization. -/
theorem separable_cost_price_bound (ps : List ℕ)
    (primes : ∀ q ∈ ps, q.Prime) (W : ℕ → ℕ) (d C : ℕ)
    (product : (costTokens d ps).prod = d)
    (covered : C ≤ scale + ((costTokens d ps).map W).sum) :
    (C : ℚ) / scale ≤ FleetSeparableTokenBound.primeWeight (separableWeight W) d := by
  let qs := costTokens d ps
  have qs_prime : ∀ q ∈ qs, q.Prime := by
    intro q member
    exact primes q (costTokens_mem d ps member)
  have representation := FleetSeparableTokenBound.primeWeight_eq_of_prime_tokens
    (separableWeight W) qs d product qs_prime
  rw [representation]
  have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  have coveredQ : (C : ℚ) ≤ (scale : ℚ) + (((qs.map W).sum : ℕ) : ℚ) := by
    exact_mod_cast covered
  have weight_eq : separableWeight W = fun q => 1 + (W q : ℚ) / scale :=
    funext (separableWeight_eq W)
  calc
    (C : ℚ) / scale ≤ ((scale : ℚ) + (((qs.map W).sum : ℕ) : ℚ)) / scale :=
      div_le_div_of_nonneg_right coveredQ hs.le
    _ = 1 + (qs.map (fun q => (W q : ℚ) / scale)).sum := by
      rw [add_div, div_self hs.ne', separableIncrement_sum]
    _ ≤ (qs.map (fun q => 1 + (W q : ℚ) / scale)).prod :=
      FleetSeparableTokenBound.one_add_sum_le_prod
        (fun q => (W q : ℚ) / scale) (fun _ => by positivity) qs
    _ = (qs.map (separableWeight W)).prod := by rw [weight_eq]

theorem roundedSeparable_bound (ps : List ℕ) (W : ℕ → ℕ) :
    (ps.map (separableWeight W)).prod ≤ (roundedSeparable ps W : ℚ) / scale := by
  exact FleetRoundedProduct.rounded_product_bound scale (fun n => ceilDiv n scale)
    (fun q => scale + W q) scale_positive (fun n => ceilDiv_cover n scale scale_positive) ps

theorem Witness.nonpure_separable_bound {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (ds : List ℕ) (C W : ℕ → ℕ)
    (complete : ∀ d : ℕ, d ∣ s.budget → d ∈ ds)
    (prices : priceChecks composite s ds C = true)
    (covers : separableChecks s.tokens ds C W = true) :
    (∏ r ∈ w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a),
      refinedCharge composite r) ≤ (roundedSeparable s.tokens W : ℚ) / scale := by
  let Q := w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)
  have sub : Q ⊆ w.terminals := Finset.filter_subset _ _
  have budget : (∏ r ∈ Q, FleetOddTerminalCost.oddCost r) ∣ s.budget :=
    (Finset.prod_dvd_prod_of_subset Q w.terminals FleetOddTerminalCost.oddCost sub).trans
      w.terminal_odd_budget
  have large : ∀ r ∈ Q, 1 < FleetOddTerminalCost.oddCost r := by
    intro r hr
    exact FleetOddTerminalCost.oddCost_gt_one r (Finset.mem_filter.mp hr).2
  have nonnegative : ∀ r ∈ Q, 0 ≤ refinedCharge composite r := by
    intro r hr
    exact refinedCharge_nonneg composite r (by
      have := (w.primes_three r (w.terminals_subset (sub hr))).2
      omega)
  have covered : ∀ r ∈ Q, refinedCharge composite r ≤
      FleetSeparableTokenBound.primeWeight (separableWeight W)
        (FleetOddTerminalCost.oddCost r) := by
    intro r hr
    let d := FleetOddTerminalCost.oddCost r
    have costbig : 1 < d := large r hr
    have costdiv : d ∣ s.budget :=
      (Finset.dvd_prod_of_mem FleetOddTerminalCost.oddCost hr).trans budget
    have price := priceChecks_sound composite s ds C prices d (complete d costdiv) costbig
    have token_cover := separableChecks_sound s.tokens ds C W covers d
      (complete d costdiv) costbig
    have member := w.terminals_subset (sub hr)
    have charge_bound := refinedCharge_le_dyadic_price composite sound r s.lower d (C d)
      (w.primes_three r member).1 (w.primes_three r member).2
      (w.support_primes r member).2 rfl price
    exact charge_bound.trans (separable_cost_price_bound s.tokens w.token_primes W d (C d)
      token_cover.1 token_cover.2)
  have paid := FleetSeparableTokenBound.prod_le_token_product s.tokens w.token_primes
    (separableWeight W) (separableWeight_one_le W) Q FleetOddTerminalCost.oddCost
    (refinedCharge composite) large nonnegative covered budget
  exact paid.trans (roundedSeparable_bound s.tokens W)

/-- A successful separable packet is incompatible with an exact state witness.
    The heuristic used to propose the token increments does not enter this proof. -/
theorem leafOKSeparable_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (s : State)
    (accepted : leafOKSeparable composite s = true) : ¬ Counterexample s := by
  rintro ⟨w⟩
  let packet := makeSeparableBounds composite s
  have checks : smallPureCheck composite = true ∧
      priceChecks composite s packet.divisors (fun d => lookup d packet.prices) = true ∧
      separableChecks s.tokens packet.divisors (fun d => lookup d packet.prices)
        (fun q => lookup q packet.weights) = true ∧
      purePriceChecks composite s.lower = true ∧
      decide (packet.combined * s.needDen < scale * s.needNum) = true := by
    simpa only [leafOKSeparable, Bool.and_eq_true, and_assoc] using accepted
  have complete : ∀ d : ℕ, d ∣ s.budget → d ∈ packet.divisors := by
    intro d hd
    exact sortedDivisors_complete s w.token_primes d hd
  let P := w.terminals.filter (fun r => ∃ a : ℕ, r + 1 = 2 ^ a)
  let Q := w.terminals \ P
  have sub : P ⊆ w.terminals := Finset.filter_subset _ _
  have Qeq : Q = w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a) := by
    ext r
    simp only [Q, P, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have nonpure : (∏ r ∈ Q, refinedCharge composite r) ≤ (packet.nonpure : ℚ) / scale := by
    rw [Qeq]
    exact w.nonpure_separable_bound composite sound packet.divisors
      (fun d => lookup d packet.prices) (fun q => lookup q packet.weights)
      complete checks.2.1 checks.2.2.1
  have pure : (∏ r ∈ P, refinedCharge composite r) ≤ (packet.pure : ℚ) / scale := by
    apply pure_refined_product_bound composite sound P s.lower
    · intro r hr
      exact (w.primes_three r (w.terminals_subset (sub hr))).1
    · intro r hr
      exact (w.primes_three r (w.terminals_subset (sub hr))).2
    · intro r hr
      exact (w.support_primes r (w.terminals_subset (sub hr))).2
    · intro r hr
      exact (Finset.mem_filter.mp hr).2
    · exact checks.1
    · exact checks.2.2.2.1
  have rounded : ((packet.nonpure : ℚ) / scale) * ((packet.pure : ℚ) / scale) ≤
      (packet.combined : ℚ) / scale :=
    FleetRoundedProduct.rounding_step scale (fun n => ceilDiv n scale) scale_positive
      (fun n => ceilDiv_cover n scale scale_positive) packet.nonpure packet.pure
  have bounded : (∏ r ∈ w.terminals, refinedCharge composite r) ≤
      (packet.combined : ℚ) / scale := by
    calc
      (∏ r ∈ w.terminals, refinedCharge composite r) =
          (∏ r ∈ Q, refinedCharge composite r) * (∏ r ∈ P, refinedCharge composite r) :=
        (Finset.prod_sdiff sub).symm
      _ ≤ ((packet.nonpure : ℚ) / scale) * ((packet.pure : ℚ) / scale) := by
        apply mul_le_mul nonpure pure
        · apply Finset.prod_nonneg
          intro r hr
          exact refinedCharge_nonneg composite r (by
            have := (w.primes_three r (w.terminals_subset (sub hr))).2
            omega)
        · positivity
      _ ≤ (packet.combined : ℚ) / scale := rounded
  have numeric : packet.combined * s.needDen < scale * s.needNum :=
    of_decide_eq_true checks.2.2.2.2
  have final : (packet.combined : ℚ) / scale < s.need := by
    have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
    have hd : (0 : ℚ) < s.needDen := by exact_mod_cast s.needDen_positive
    change (packet.combined : ℚ) / scale < (s.needNum : ℚ) / s.needDen
    apply (div_lt_div_iff₀ hs hd).mpr
    have crossed : (packet.combined : ℚ) * s.needDen < (scale : ℚ) * s.needNum := by
      exact_mod_cast numeric
    simpa only [mul_comm] using crossed
  exact (not_lt_of_ge bounded) ((w.need_lt_refined_terminals composite sound).trans' final)

theorem leafOKTiered_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (s : State)
    (accepted : leafOKTiered composite s = true) : ¬ Counterexample s :=
  leafOKTiered_sound_of Counterexample composite
    (leafOKSeparable_sound composite sound) (leaf_sound composite sound) s accepted

end FleetCertificate
