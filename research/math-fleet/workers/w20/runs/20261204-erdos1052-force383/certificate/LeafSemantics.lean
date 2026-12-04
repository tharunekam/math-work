import Mathlib

/- Assemble after ChargeSemantics, PureCapSemantics and StepSemantics. -/
open scoped BigOperators Classical

namespace FleetCertificate

theorem sortedDivisors_complete (s : State) (primes : ∀ q ∈ s.tokens, q.Prime)
    (d : ℕ) (divisor : d ∣ s.budget) : d ∈ sortedDivisors s := by
  have h := divisorList_complete s.tokens primes divisor
  simpa [sortedDivisors] using h

theorem Witness.refined_forest {s : State} (w : Witness s) (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) :
    (∏ r ∈ w.support, (((r : ℚ) + 1) / r)) ≤
      ∏ r ∈ terminalSet w.support, refinedCharge composite r := by
  apply FleetRefinedForest.refined_leaf_product w.support (terminalSet w.support)
    (terminalSet_subset w.support)
    (fun r hr => by have := (w.primes_three r hr).2; omega)
    (terminalSet_child w.support) w.unique_parent (parentFloor composite)
  · intro r hr
    apply parentFloor_growth
    have := (w.primes_three r hr).2
    omega
  · intro r hr i hi edge
    exact parentFloor_first composite sound r i (w.primes_three r hr).1
      (w.primes_three i hi).1 (w.primes_three r hr).2 (w.primes_three i hi).2 edge

theorem Witness.need_lt_refined_terminals {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime) :
    s.need < ∏ r ∈ w.terminals, refinedCharge composite r := by
  have zlarge : 1 < w.reserved := by
    have := huge_large
    have := w.reserved_large
    omega
  have zcap : refinedCharge composite w.reserved ≤ seedCap :=
    (refinedCharge_le_coarse composite w.reserved zlarge).trans
      (FleetReservedTerminalBudget.charge_antitone
        (by have := huge_large; omega) w.reserved_large)
  have erased := FleetRefinedForest.weighted_erase_cap (terminalSet w.support)
    w.reserved (refinedCharge composite) seedCap
    (fun r hr => refinedCharge_nonneg composite r (by
      have := (w.primes_three r (terminalSet_subset w.support hr)).2
      omega)) seedCap_one_le zcap
  have bounded := (w.refined_forest composite sound).trans erased
  have lower := w.euler_lower.trans_le bounded
  rw [← s.need_seedCap, mul_comm s.need seedCap] at lower
  by_contra! bad
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left bad seedCap_positive.le)) lower

theorem Witness.nonpure_refined_bound {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (prices : priceChecks composite s (makeBounds composite s).divisors
      (fun d => lookup d (makeBounds composite s).prices) = true)
    (potentials : potentialChecks (makeBounds composite s).divisors
      (fun d => lookup d (makeBounds composite s).prices)
      (fun e => lookup e (makeBounds composite s).potentials) = true) :
    (∏ r ∈ w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a),
      refinedCharge composite r) ≤
        (lookup s.budget (makeBounds composite s).potentials : ℚ) / scale := by
  let packet := makeBounds composite s
  let Q := w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)
  let C := fun d => lookup d packet.prices
  let B := fun e => lookup e packet.potentials
  have complete : ∀ e : ℕ, e ∣ s.budget → e ∈ packet.divisors := by
    intro e he
    exact sortedDivisors_complete s w.token_primes e he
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

/-- A successful numeric leaf is incompatible with an exact state witness.
    Every table value is used through its checked inequalities. -/
theorem leaf_sound (composite : ℕ → Bool)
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
    exact w.nonpure_refined_bound composite sound checks.2.1 checks.2.2.1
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
  have rounded : ((lookup s.budget packet.potentials : ℚ) / scale) *
      ((packet.pure : ℚ) / scale) ≤ (packet.combined : ℚ) / scale :=
    FleetRoundedProduct.rounding_step scale (fun n => ceilDiv n scale) scale_positive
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
  have numeric : packet.combined * s.needDen < scale * s.needNum :=
    of_decide_eq_true checks.2.2.2.2
  have final : (packet.combined : ℚ) / scale < s.need := by
    have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
    have hd : (0 : ℚ) < s.needDen := by exact_mod_cast s.needDen_positive
    apply (div_lt_div_iff₀ hs hd).mpr
    have crossed : (packet.combined : ℚ) * s.needDen < (scale : ℚ) * s.needNum := by
      exact_mod_cast numeric
    simpa only [mul_comm] using crossed
  exact (not_lt_of_ge bounded) ((w.need_lt_refined_terminals composite sound).trans' final)

end FleetCertificate
