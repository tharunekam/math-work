import Mathlib

/- UNCOMPILED ALTERNATIVE SEMANTIC FACTORING.
Requires Core/Engine/Bounds, CertificateBoundsFast, ChargeSemantics,
PureCapSemantics, StepSemantics, and the common LeafSemantics prefix through
Witness.need_lt_refined_terminals. It may also follow the complete existing
LeafSemantics while the alternative is checked. The existing source is unchanged.
The generic argument trusts only explicit packet equalities and checked bounds;
it does not depend on how either packet producer enumerates or orders its rows. -/
open scoped BigOperators Classical

namespace FleetCertificate

/-- The nonpure terminal argument depends only on complete divisor coverage and
    the verified scalar inequalities in the supplied packet. -/
theorem Witness.nonpure_refined_packet_bound {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (packet : BoundsPacket)
    (complete : ∀ e : ℕ, e ∣ s.budget → e ∈ packet.divisors)
    (prices : priceChecks composite s packet.divisors
      (fun d => lookup d packet.prices) = true)
    (potentials : potentialChecks packet.divisors
      (fun d => lookup d packet.prices)
      (fun e => lookup e packet.potentials) = true) :
    (∏ r ∈ w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a),
      refinedCharge composite r) ≤
        (lookup s.budget packet.potentials : ℚ) / scale := by
  let Q := w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)
  let C := fun d => lookup d packet.prices
  let B := fun e => lookup e packet.potentials
  have checks := potentialChecks_sound s.budget packet.divisors C B complete potentials
  have scaled := FleetFixedPointKnapsack.certificate_scaling s.budget scale C B
    scale_positive checks.1 checks.2
  have sub : Q ⊆ w.terminals := Finset.filter_subset _ _
  have budget : (∏ r ∈ Q, FleetOddTerminalCost.oddCost r) ∣ s.budget :=
    (Finset.prod_dvd_prod_of_subset Q w.terminals FleetOddTerminalCost.oddCost sub).trans
      w.terminal_odd_budget
  have priced : ∀ r ∈ Q,
      refinedCharge composite r ≤ (C (FleetOddTerminalCost.oddCost r) : ℚ) / scale := by
    intro r hr
    have nonpure := (Finset.mem_filter.mp hr).2
    have costbig := FleetOddTerminalCost.oddCost_gt_one r nonpure
    have costdiv : FleetOddTerminalCost.oddCost r ∣ s.budget :=
      (Finset.dvd_prod_of_mem FleetOddTerminalCost.oddCost hr).trans budget
    have price := priceChecks_sound composite s packet.divisors C prices
      (FleetOddTerminalCost.oddCost r) (complete _ costdiv) costbig
    have member := w.terminals_subset (sub hr)
    exact refinedCharge_le_dyadic_price composite sound r s.lower
      (FleetOddTerminalCost.oddCost r) (C (FleetOddTerminalCost.oddCost r))
      (w.primes_three r member).1 (w.primes_three r member).2
      (w.support_primes r member).2 rfl price
  exact FleetDivisorKnapsack.prod_le_of_divisor_certificate s.budget
    FleetOddTerminalCost.oddCost (refinedCharge composite)
    (fun d => (C d : ℚ) / scale) (fun e => (B e : ℚ) / scale)
    scaled.1 scaled.2 Q s.budget (dvd_refl _)
    (fun r hr => FleetOddTerminalCost.oddCost_gt_one r (Finset.mem_filter.mp hr).2)
    (fun r hr => refinedCharge_nonneg composite r (by
      have := (w.primes_three r (w.terminals_subset (sub hr))).2
      omega)) priced budget

/-- A supplied packet excludes a state whenever its divisor coverage, prices,
    potential inequalities, pure factor, rounding formula, and final strict
    comparison have all been justified. No packet producer is mentioned. -/
theorem packet_leaf_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (s : State)
    (packet : BoundsPacket)
    (complete : ∀ e : ℕ, e ∣ s.budget → e ∈ packet.divisors)
    (pure_eq : packet.pure = roundedPure composite s.lower)
    (combined_eq : packet.combined =
      ceilDiv (lookup s.budget packet.potentials * packet.pure) scale)
    (small : smallPureCheck composite = true)
    (prices : priceChecks composite s packet.divisors
      (fun d => lookup d packet.prices) = true)
    (potentials : potentialChecks packet.divisors
      (fun d => lookup d packet.prices)
      (fun e => lookup e packet.potentials) = true)
    (pure_prices : purePriceChecks composite s.lower = true)
    (numeric : packet.combined * s.needDen < scale * s.needNum) :
    ¬ Counterexample s := by
  rintro ⟨w⟩
  let P := w.terminals.filter (fun r => ∃ a : ℕ, r + 1 = 2 ^ a)
  let Q := w.terminals \ P
  have sub : P ⊆ w.terminals := Finset.filter_subset _ _
  have Qeq : Q = w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a) := by
    ext r
    simp only [Q, P, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have nonpure : (∏ r ∈ Q, refinedCharge composite r) ≤
      (lookup s.budget packet.potentials : ℚ) / scale := by
    rw [Qeq]
    exact w.nonpure_refined_packet_bound composite sound packet complete prices potentials
  have pure : (∏ r ∈ P, refinedCharge composite r) ≤ (packet.pure : ℚ) / scale := by
    rw [pure_eq]
    apply pure_refined_product_bound composite sound P s.lower
    · intro r hr
      exact (w.primes_three r (w.terminals_subset (sub hr))).1
    · intro r hr
      exact (w.primes_three r (w.terminals_subset (sub hr))).2
    · intro r hr
      exact (w.support_primes r (w.terminals_subset (sub hr))).2
    · intro r hr
      exact (Finset.mem_filter.mp hr).2
    · exact small
    · exact pure_prices
  have rounded : ((lookup s.budget packet.potentials : ℚ) / scale) *
      ((packet.pure : ℚ) / scale) ≤ (packet.combined : ℚ) / scale := by
    rw [combined_eq]
    exact FleetRoundedProduct.rounding_step scale (fun n => ceilDiv n scale) scale_positive
      (fun n => ceilDiv_cover n scale scale_positive)
      (lookup s.budget packet.potentials) packet.pure
  have bounded : (∏ r ∈ w.terminals, refinedCharge composite r) ≤
      (packet.combined : ℚ) / scale := by
    calc
      (∏ r ∈ w.terminals, refinedCharge composite r) =
          (∏ r ∈ Q, refinedCharge composite r) * (∏ r ∈ P, refinedCharge composite r) :=
        (Finset.prod_sdiff sub).symm
      _ ≤ ((lookup s.budget packet.potentials : ℚ) / scale) *
          ((packet.pure : ℚ) / scale) := by
        apply mul_le_mul nonpure pure
        · apply Finset.prod_nonneg
          intro r hr
          exact refinedCharge_nonneg composite r (by
            have := (w.primes_three r (w.terminals_subset (sub hr))).2
            omega)
        · positivity
      _ ≤ (packet.combined : ℚ) / scale := rounded
  have final : (packet.combined : ℚ) / scale < s.need := by
    have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
    have hd : (0 : ℚ) < s.needDen := by exact_mod_cast s.needDen_positive
    change (packet.combined : ℚ) / scale < (s.needNum : ℚ) / s.needDen
    apply (div_lt_div_iff₀ hs hd).mpr
    have crossed : (packet.combined : ℚ) * s.needDen < (scale : ℚ) * s.needNum := by
      exact_mod_cast numeric
    simpa only [mul_comm] using crossed
  exact (not_lt_of_ge bounded) ((w.need_lt_refined_terminals composite sound).trans' final)

/-- The existing producer is an instance of the packet theorem. This name is
    deliberately distinct from leaf_sound so both versions can be checked. -/
theorem leaf_sound_via_packet (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (s : State)
    (accepted : leafOK composite s = true) : ¬ Counterexample s := by
  rintro ⟨w⟩
  let packet := makeBounds composite s
  have checks : smallPureCheck composite = true ∧
      priceChecks composite s packet.divisors (fun d => lookup d packet.prices) = true ∧
      potentialChecks packet.divisors (fun d => lookup d packet.prices)
        (fun e => lookup e packet.potentials) = true ∧
      purePriceChecks composite s.lower = true ∧
      decide (packet.combined * s.needDen < scale * s.needNum) = true := by
    simpa only [leafOK, Bool.and_eq_true, and_assoc] using accepted
  have complete : ∀ e : ℕ, e ∣ s.budget → e ∈ packet.divisors := by
    intro e he
    exact sortedDivisors_complete s w.token_primes e he
  exact packet_leaf_sound composite sound s packet complete rfl rfl
    checks.1 checks.2.1 checks.2.2.1 checks.2.2.2.1
    (of_decide_eq_true checks.2.2.2.2) ⟨w⟩

/-- The alternative producer supplies a different packet. Its faster validator
    is converted to the original scalar checks using witness token primality;
    no equality between the two generated packets is required. -/
theorem leafOKFast_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (s : State)
    (accepted : leafOKFast composite s = true) : ¬ Counterexample s := by
  rintro ⟨w⟩
  let packet := makeBoundsFast composite s
  have checks : smallPureCheck composite = true ∧
      priceChecks composite s packet.divisors (fun d => lookup d packet.prices) = true ∧
      potentialChecksFast s.tokens packet.divisors (fun d => lookup d packet.prices)
        (fun e => lookup e packet.potentials) = true ∧
      purePriceChecks composite s.lower = true ∧
      decide (packet.combined * s.needDen < scale * s.needNum) = true := by
    simpa only [leafOKFast, Bool.and_eq_true, and_assoc] using accepted
  have complete : ∀ e : ℕ, e ∣ s.budget → e ∈ packet.divisors := by
    intro e he
    exact sortedDivisors_complete s w.token_primes e he
  have potentials : potentialChecks packet.divisors
      (fun d => lookup d packet.prices) (fun e => lookup e packet.potentials) = true :=
    potentialChecksFast_implies s.tokens packet.divisors
      (fun d => lookup d packet.prices) (fun e => lookup e packet.potentials)
      w.token_primes checks.2.2.1
  exact packet_leaf_sound composite sound s packet complete rfl rfl
    checks.1 checks.2.1 potentials checks.2.2.2.1
    (of_decide_eq_true checks.2.2.2.2) ⟨w⟩

end FleetCertificate
