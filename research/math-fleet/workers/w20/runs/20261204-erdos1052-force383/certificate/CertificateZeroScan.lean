import Mathlib

/- Optional zero-scan price tier. A validated table hit uses the exact price.
On a miss use a conservative bound without evaluating any primality oracle or
searching through powers. The cap at 2^100 handles arbitrary numerical states:
the generic dyadic oracle has only 100 units of fuel. -/
namespace FleetCertificate.SharedPrice

private theorem zeroScan_stop_or_exhaust (p : ℕ → Bool) (fuel start : ℕ) :
    p (scan p fuel start) = false ∨ scan p fuel start = start + fuel := by
  induction fuel generalizing start with
  | zero => exact Or.inr rfl
  | succ fuel ih =>
    cases h : p start with
    | false => simp [scan, h]
    | true =>
      have e : scan p (fuel + 1) start = scan p fuel (start + 1) := by simp [scan, h]
      rcases ih (start + 1) with stop | exhausted
      · exact Or.inl (by rw [e]; exact stop)
      · exact Or.inr (by omega)

def zeroScanFloor (q N : ℕ) : ℕ := max (min N (2 ^ 100)) (2 * q - 1)

theorem zeroScanFloor_le (bad : ℕ → Bool) (q N : ℕ) (positive : 0 < q) :
    zeroScanFloor q N ≤ dyadicFloor bad q N := by
  let e := fun a : ℕ => decide (q * 2 ^ a - 1 < N) ||
    (decide (q * 2 ^ a - 1 < scanLimit) && bad (q * 2 ^ a - 1))
  let i := scan e 100 1
  have start : 1 ≤ i := scan_ge e 100 1
  have base := Nat.sub_le_sub_right (Nat.mul_le_mul_left q
    (Nat.pow_le_pow_right (by decide : 0 < 2) start)) 1
  have first : 2 * q - 1 ≤ q * 2 ^ i - 1 := by
    simpa only [pow_one, Nat.mul_comm 2 q] using base
  have lower : min N (2 ^ 100) ≤ q * 2 ^ i - 1 := by
    rcases zeroScan_stop_or_exhaust e 100 1 with stop | exhaust
    · have stopped : e i = false := stop
      apply (min_le_left N (2 ^ 100)).trans
      by_contra! small
      have excluded : e i = true := by simp [e, small]
      have impossible : true = false := excluded.symm.trans stopped
      cases impossible
    · have full : i = 101 := exhaust
      rw [full]
      have bound := Nat.mul_le_mul_right (2 ^ 101) (show 1 ≤ q from positive)
      have one : (2 : ℕ)^101 ≤ q * 2^101 := by simpa only [one_mul] using bound
      exact (min_le_right N (2^100)).trans <|
        (by decide : (2:ℕ)^100 ≤ 2^101-1).trans (Nat.sub_le_sub_right one 1)
  exact max_le lower first

def zeroScanIncrement (t : PriceTree) (N m q : ℕ) : ℕ :=
  let singleton := match query q N t with
    | some v => v - scale
    | none => ceilDiv (2 * scale) (zeroScanFloor q N - 1)
  max singleton (ceilDiv scale (linearLower N m q - 1))

def zeroScanLeaf (bad : ℕ → Bool) (t : PriceTree) (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let U := (s.tokens.map (zeroScanIncrement t s.lower m)).sum
  let P := roundedPure bad s.lower
  let T := 2 ^ s.exponent
  let K := 9 * s.budget
  decide (U < scale ∧ K ≤ 2 * T ∧ (P + 1) * T < K * (scale - U))

theorem zeroScanChecks (bad : ℕ → Bool) (t : PriceTree) (valid : treeValid bad t = true)
    (s : State) (primes : ∀ q ∈ s.tokens, q.Prime) (large : 3 < s.lower) :
    linearChecks bad s (linearMinimum s.tokens)
      (zeroScanIncrement t s.lower (linearMinimum s.tokens)) = true := by
  let m := linearMinimum s.tokens
  let W := zeroScanIncrement t s.lower m
  apply linear_all_intro
  intro q hq
  let r := dyadicFloor bad q s.lower
  let z := zeroScanFloor q s.lower
  let L := linearLower s.lower m q
  have qtwo := (primes q hq).two_le
  have rlarge : 1 < r := dyadicFloor_one_lt_of_token bad q s.lower (primes q hq)
  have zsmall : z ≤ r := zeroScanFloor_le bad q s.lower (primes q hq).pos
  have zbase : 2 * q - 1 ≤ z := le_max_right _ _
  have zden : 0 < z - 1 := by omega
  have Lge : s.lower ≤ L := le_max_left _ _
  have Lden : 0 < L - 1 := by omega
  have halfWeight : ceilDiv scale (L - 1) ≤ W q := le_max_right _ _
  have half := (ceilDiv_cover scale (L - 1) Lden).trans
    (Nat.mul_le_mul_right (L - 1) halfWeight)
  have price : chargeCheck bad r (scale + W q) = true := by
    cases hit : query q s.lower t with
    | none =>
      have first : ceilDiv (2 * scale) (z - 1) ≤ W q := by
        change _ ≤ zeroScanIncrement t s.lower m q
        unfold zeroScanIncrement
        rw [hit]
        exact le_max_left _ _
      exact coarseSum_price bad r (W q) rlarge
        ((ceilDiv_cover (2 * scale) (z - 1) zden).trans
          (Nat.mul_le_mul first (Nat.sub_le_sub_right zsmall 1)))
    | some v =>
      have exactPrice : roundedCharge bad r = v := query_ok bad q s.lower v t valid hit
      have first : v - scale ≤ W q := by
        change _ ≤ zeroScanIncrement t s.lower m q
        unfold zeroScanIncrement
        rw [hit]
        exact le_max_left _ _
      exact roundedCharge_checked_of_le bad r (scale + W q) rlarge (by omega)
  have row : (decide (m ≤ q) && chargeCheck bad r (scale + W q) &&
      decide (scale ≤ W q * (L - 1))) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨decide_eq_true (linearMinimum_le s.tokens q hq), price⟩, decide_eq_true half⟩
  exact row

theorem zeroScanLeaf_sound (bad : ℕ → Bool)
    (sound : ∀ n, bad n = true → ¬ n.Prime) (small : smallPureCheck bad = true)
    (t : PriceTree) (valid : treeValid bad t = true) (s : State)
    (accepted : zeroScanLeaf bad t s = true) : ¬ Counterexample s := by
  rintro ⟨w⟩
  exact w.false_of_checked_sum bad sound small (linearMinimum s.tokens)
    (zeroScanIncrement t s.lower (linearMinimum s.tokens))
    (zeroScanChecks bad t valid s w.token_primes w.lower_large)
    (of_decide_eq_true accepted)

end FleetCertificate.SharedPrice
