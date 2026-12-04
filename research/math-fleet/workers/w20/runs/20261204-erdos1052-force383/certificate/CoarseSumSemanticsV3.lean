import Mathlib

/- UNCOMPILED V3 REPLACEMENT for CoarseSumSemantics.lean (same public API). Uses CertificateCoarseSum, LinearLeafSemantics,
LinearDirectSemantics and their mathematical dependencies. The cheap leaf is a
sufficient cap using only the original dyadic scan and the universal charge
bound; a code-1 leaf may still use the existing full direct producer. -/
open scoped BigOperators Classical

namespace FleetCertificate

/-- The direct crossing criterion is also sufficient for its Boolean check. -/
theorem chargeCheck_of_upper_bound (composite : ℕ → Bool) (r C : ℕ)
    (large : 1 < r) (bound : refinedCharge composite r ≤ (C : ℚ) / scale) :
    chargeCheck composite r C = true := by
  have g := parentFloor_one_lt composite r large
  have g1 : 1 ≤ parentFloor composite r := g.le
  have den : 0 < chargeDen composite r :=
    Nat.mul_pos (Nat.zero_lt_one.trans large) (Nat.sub_pos_of_lt g)
  have denQ : (0 : ℚ) < chargeDen composite r := by exact_mod_cast den
  have scaleQ : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  have identity : refinedCharge composite r =
      (chargeNum composite r : ℚ) / (chargeDen composite r : ℚ) := by
    rw [refinedCharge, div_mul_div_comm]
    simp only [chargeNum, chargeDen, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub g1]
  rw [identity] at bound
  have crossed := (div_le_div_iff₀ denQ scaleQ).mp bound
  have num : (scale : ℚ) * (chargeNum composite r : ℚ) ≤
      (C : ℚ) * (chargeDen composite r : ℚ) := by simpa only [mul_comm] using crossed
  apply decide_eq_true
  exact ⟨large, den, by exact_mod_cast num⟩

theorem coarseSum_price (composite : ℕ → Bool) (r W : ℕ) (large : 1 < r)
    (cover : 2 * scale ≤ W * (r - 1)) :
    chargeCheck composite r (scale + W) = true := by
  have rr : (1 : ℚ) < r := by exact_mod_cast large
  have den : (0 : ℚ) < (r : ℚ) - 1 := sub_pos.mpr rr
  have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  have crossed : (2 : ℚ) * scale ≤ (W : ℚ) * ((r - 1 : ℕ) : ℚ) := by
    exact_mod_cast cover
  rw [Nat.cast_sub large.le, Nat.cast_one] at crossed
  have excess : (2 : ℚ) / ((r : ℚ) - 1) ≤ (W : ℚ) / scale :=
    (div_le_div_iff₀ den hs).mpr crossed
  have generic : ((r : ℚ) + 1) / ((r : ℚ) - 1) = 1 + 2 / ((r : ℚ) - 1) := by
    field_simp [den.ne'] <;> ring
  apply chargeCheck_of_upper_bound composite r (scale + W) large
  apply (refinedCharge_le_coarse composite r large).trans
  rw [generic, Nat.cast_add, add_div, div_self hs.ne']
  simpa only [add_comm] using add_le_add_left excess 1

theorem coarseSumChecks_by_construction (composite : ℕ → Bool) (s : State)
    (primes : ∀ q ∈ s.tokens, q.Prime) (large : 3 < s.lower) :
    linearChecks composite s (linearMinimum s.tokens)
      (coarseSumIncrement composite s.lower (linearMinimum s.tokens)) = true := by
  let m := linearMinimum s.tokens
  let W := coarseSumIncrement composite s.lower m
  apply linear_all_intro
  intro q hq
  let r := dyadicFloor composite q s.lower
  let L := linearLower s.lower m q
  have rlarge : 1 < r := dyadicFloor_one_lt_of_token composite q s.lower (primes q hq)
  have rden : 0 < r - 1 := by omega
  have Lge : s.lower ≤ L := le_max_left _ _
  have Lden : 0 < L - 1 := by omega
  have first : ceilDiv (2 * scale) (r - 1) ≤ W q := le_max_left _ _
  have second : ceilDiv scale (L - 1) ≤ W q := le_max_right _ _
  have firstPaid := (ceilDiv_cover (2 * scale) (r - 1) rden).trans
    (Nat.mul_le_mul_right (r - 1) first)
  have secondPaid := (ceilDiv_cover scale (L - 1) Lden).trans
    (Nat.mul_le_mul_right (L - 1) second)
  have row : (decide (m ≤ q) && chargeCheck composite r (scale + W q) &&
      decide (scale ≤ W q * (L - 1))) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨decide_eq_true (linearMinimum_le s.tokens q hq),
      coarseSum_price composite r (W q) rlarge firstPaid⟩, decide_eq_true secondPaid⟩
  exact row

/-- Multiplying out shows that the omitted terms in
    product(1+x_i) * (1-sum x_i) ≤ 1 all have the favorable sign. -/
theorem prod_one_add_mul_one_sub_sum (x : ℕ → ℚ)
    (nonnegative : ∀ q, 0 ≤ x q) (xs : List ℕ) :
    (xs.map (fun q => 1 + x q)).prod * (1 - (xs.map x).sum) ≤ 1 := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    let u := (xs.map x).sum
    let p := (xs.map (fun a => 1 + x a)).prod
    have hu : 0 ≤ u := FleetSeparableTokenBound.list_sum_nonneg x nonnegative xs
    have hp : 0 ≤ p := by
      have h := FleetSeparableTokenBound.list_prod_one_le
        (fun a => 1 + x a) (fun a => le_add_of_nonneg_right (nonnegative a)) xs
      exact zero_le_one.trans h
    have step : (1 + x q) * (1 - (x q + u)) ≤ 1 - u := by
      nlinarith only [sq_nonneg (x q), mul_nonneg (nonnegative q) hu]
    change ((1 + x q) * p) * (1 - (x q + u)) ≤ 1
    calc
      ((1 + x q) * p) * (1 - (x q + u)) =
          p * ((1 + x q) * (1 - (x q + u))) := by ring
      _ ≤ p * (1 - u) := mul_le_mul_of_nonneg_left step hp
      _ ≤ 1 := ih

theorem coarseSum_scaled_sum (W : ℕ → ℕ) (ps : List ℕ) :
    (ps.map (fun q => (W q : ℚ) / scale)).sum =
      (((ps.map W).sum : ℕ) : ℚ) / scale := by
  induction ps with
  | nil => simp
  | cons q ps ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]

theorem coarseSum_weight_product (ps : List ℕ) (W : ℕ → ℕ)
    (small : (ps.map W).sum < scale) :
    (ps.map (linearWeight W)).prod ≤ (scale : ℚ) / ((scale - (ps.map W).sum : ℕ) : ℚ) := by
  let U := (ps.map W).sum
  let x := fun q : ℕ => (W q : ℚ) / scale
  have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  have hu : (U : ℚ) < scale := by exact_mod_cast small
  have paid := prod_one_add_mul_one_sub_sum x (fun q => by dsimp [x]; positivity) ps
  have weights : (fun q => 1 + x q) = linearWeight W :=
    funext (fun q => (linearWeight_eq W q).symm)
  rw [weights, coarseSum_scaled_sum] at paid
  have short : (0 : ℚ) < 1 - (U : ℚ) / scale := sub_pos.mpr ((div_lt_one hs).mpr hu)
  have cap : (ps.map (linearWeight W)).prod ≤ 1 / (1 - (U : ℚ) / scale) :=
    (le_div_iff₀ short).mpr paid
  apply cap.trans_eq
  change (1 : ℚ) / (1 - (U : ℚ) / scale) = (scale : ℚ) / ((scale - U : ℕ) : ℚ)
  rw [Nat.cast_sub small.le]
  change (1 : ℚ) / (1 - (U : ℚ) / scale) = (scale : ℚ) / ((scale : ℚ) - U)
  have den : (scale : ℚ) - U ≠ 0 := (sub_pos.mpr hu).ne'
  apply (div_eq_div_iff short.ne' den).mpr
  field_simp [hs.ne'] <;> ring

/-- The tiny fixed correction changes K/T by less than one scaled unit under
    K≤2T. The comparison below uses only an additive unit on the pure numerator. -/
theorem coarseSum_need_cross (s : State) (P U : ℕ)
    (two : 9 * s.budget ≤ 2 * 2 ^ s.exponent)
    (test : (P + 1) * 2 ^ s.exponent < 9 * s.budget * (scale - U)) :
    P * s.needDen < s.needNum * (scale - U) := by
  let K := 9 * s.budget
  let T := 2 ^ s.exponent
  let D := scale - U
  let F := (huge + 1) ^ 2
  let A := huge * (huge - 1)
  let E := 3 * huge + 1
  have correction : 2 * scale * E ≤ F := by
    change 2 * scale * (3 * huge + 1) ≤ (huge + 1) ^ 2
    decide +kernel
  have expansion : F = A + E := by
    change (huge + 1) ^ 2 = huge * (huge - 1) + (3 * huge + 1)
    decide +kernel
  have fpos : 0 < F := by
    change 0 < (huge + 1) ^ 2
    decide +kernel
  have kd : K * D ≤ (2 * T) * scale := Nat.mul_le_mul two (Nat.sub_le scale U)
  have slack : K * D * E ≤ T * F := by
    calc
      K * D * E ≤ (2 * T) * scale * E := Nat.mul_le_mul_right E kd
      _ = T * (2 * scale * E) := by ring
      _ ≤ T * F := Nat.mul_le_mul_left T correction
  have main : P * T * F + T * F < K * D * A + K * D * E := by
    calc
      P * T * F + T * F = (P + 1) * T * F := by ring
      _ < K * D * F := Nat.mul_lt_mul_of_pos_right test fpos
      _ = K * D * A + K * D * E := by rw [expansion]; ring
  have canceled : P * T * F < K * D * A := by omega
  change P * (T * F) < (K * huge * (huge - 1)) * D
  simpa only [A, mul_assoc, mul_comm, mul_left_comm] using canceled

theorem Witness.nonpure_exact_linear_product {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (m : ℕ) (W : ℕ → ℕ) (checks : linearChecks composite s m W = true) :
    (∏ r ∈ w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a),
      refinedCharge composite r) ≤ (s.tokens.map (linearWeight W)).prod := by
  let Q := w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a)
  have sub : Q ⊆ w.terminals := Finset.filter_subset _ _
  have budget : (∏ r ∈ Q, FleetOddTerminalCost.oddCost r) ∣ s.budget :=
    (Finset.prod_dvd_prod_of_subset Q w.terminals FleetOddTerminalCost.oddCost sub).trans
      w.terminal_odd_budget
  have large : ∀ r ∈ Q, 1 < FleetOddTerminalCost.oddCost r :=
    fun r hr => FleetOddTerminalCost.oddCost_gt_one r (Finset.mem_filter.mp hr).2
  have covered : ∀ r ∈ Q, refinedCharge composite r ≤
      FleetSeparableTokenBound.primeWeight (linearWeight W) (FleetOddTerminalCost.oddCost r) := by
    intro r hr
    have h := w.terminals_subset (sub hr)
    exact linear_cost_covered composite sound s w.token_primes m W checks r
      (w.primes_three r h).1 (w.primes_three r h).2 (w.support_primes r h).2 (large r hr)
      ((Finset.dvd_prod_of_mem FleetOddTerminalCost.oddCost hr).trans budget)
  have paid := FleetSeparableTokenBound.prod_le_token_product s.tokens w.token_primes
    (linearWeight W) (linearWeight_one_le W) Q FleetOddTerminalCost.oddCost
    (refinedCharge composite) large (fun r hr => refinedCharge_nonneg composite r (by
      have := (w.primes_three r (w.terminals_subset (sub hr))).2
      omega)) covered budget
  exact paid

/-- Common closing theorem for any pointwise token weights validated by
    linearChecks. The conservative coarse weights, cached exact prices, or a
    mixture can all be used with the same additive product and need correction. -/
theorem Witness.false_of_checked_sum {s : State} (w : Witness s)
    (composite : ℕ → Bool) (sound : ∀ n, composite n = true → ¬ n.Prime)
    (small : smallPureCheck composite = true) (m : ℕ) (W : ℕ → ℕ)
    (checks : linearChecks composite s m W = true)
    (facts : (s.tokens.map W).sum < scale ∧ 9 * s.budget ≤ 2 * 2 ^ s.exponent ∧
      (roundedPure composite s.lower + 1) * 2 ^ s.exponent <
        9 * s.budget * (scale - (s.tokens.map W).sum)) : False := by
  let U := (s.tokens.map W).sum
  let D := scale - U
  let P := roundedPure composite s.lower
  have dNat : 0 < D := Nat.sub_pos_of_lt facts.1
  have dpos : (0 : ℚ) < D := by exact_mod_cast dNat
  have hs : (0 : ℚ) < scale := by exact_mod_cast scale_positive
  let pure := w.terminals.filter (fun r => ∃ a : ℕ, r + 1 = 2 ^ a)
  let nonpure := w.terminals \ pure
  have sub : pure ⊆ w.terminals := Finset.filter_subset _ _
  have neq : nonpure = w.terminals.filter (fun r => ¬ ∃ a : ℕ, r + 1 = 2 ^ a) := by
    ext r
    simp only [nonpure, pure, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have nonpure_cap : (∏ r ∈ nonpure, refinedCharge composite r) ≤ (scale : ℚ) / D := by
    rw [neq]
    exact (w.nonpure_exact_linear_product composite sound m W
      checks).trans
        (coarseSum_weight_product s.tokens W facts.1)
  have pure_cap : (∏ r ∈ pure, refinedCharge composite r) ≤ (P : ℚ) / scale :=
    pure_refined_product_bound composite sound pure s.lower
      (fun r hr => (w.primes_three r (w.terminals_subset (sub hr))).1)
      (fun r hr => (w.primes_three r (w.terminals_subset (sub hr))).2)
      (fun r hr => (w.support_primes r (w.terminals_subset (sub hr))).2)
      (fun _ hr => (Finset.mem_filter.mp hr).2) small
      (purePriceChecks_by_construction composite s.lower)
  have bound : (∏ r ∈ w.terminals, refinedCharge composite r) ≤ (P : ℚ) / D := by
    calc
      (∏ r ∈ w.terminals, refinedCharge composite r) =
          (∏ r ∈ nonpure, refinedCharge composite r) *
            (∏ r ∈ pure, refinedCharge composite r) := (Finset.prod_sdiff sub).symm
      _ ≤ ((scale : ℚ) / D) * ((P : ℚ) / scale) := by
        apply mul_le_mul nonpure_cap pure_cap
        · exact Finset.prod_nonneg (fun r hr => refinedCharge_nonneg composite r (by
            have := (w.primes_three r (w.terminals_subset (sub hr))).2
            omega))
        · positivity
      _ = (P : ℚ) / D := by field_simp [hs.ne', dpos.ne']
  have crossed : P * s.needDen < s.needNum * D := coarseSum_need_cross s P U facts.2.1 facts.2.2
  have crossedQ : (P : ℚ) * s.needDen < (s.needNum : ℚ) * D := by exact_mod_cast crossed
  have hd : (0 : ℚ) < s.needDen := by exact_mod_cast s.needDen_positive
  have last : (P : ℚ) / D < s.need := (div_lt_div_iff₀ dpos hd).mpr crossedQ
  exact (not_lt_of_ge bound) ((w.need_lt_refined_terminals composite sound).trans' last)

theorem leafOKCoarseSum_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime)
    (small : smallPureCheck composite = true) (s : State)
    (accepted : leafOKCoarseSum composite s = true) : ¬ Counterexample s := by
  rintro ⟨w⟩
  exact w.false_of_checked_sum composite sound small (linearMinimum s.tokens)
    (coarseSumIncrement composite s.lower (linearMinimum s.tokens))
    (coarseSumChecks_by_construction composite s w.token_primes w.lower_large)
    (of_decide_eq_true accepted)

end FleetCertificate
