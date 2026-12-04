import Mathlib

/- Window sweep benchmark. The original 34-factor or Fermat oracle is used. -/

/- Component: certificate/CertificateCore.lean -/

namespace FleetCertificate

/-- Numeric state carried by the finite certificate.  The semantic predicate
    also carries the remaining prime support and the reserved large prime. -/
structure State where
  tokens : List ℕ
  exponent : ℕ
  lower : ℕ
  deriving DecidableEq, Repr

def huge : ℕ := 2 ^ 200
def scale : ℕ := 2 ^ 80
def State.budget (s : State) : ℕ := s.tokens.prod
def State.needNum (s : State) : ℕ :=
  9 * s.budget * huge * (huge - 1)
def State.needDen (s : State) : ℕ :=
  2 ^ s.exponent * (huge + 1) ^ 2

/-- A small extraction lemma keeps the soundness theorem independent of
    implementation-specific simplification rules for Boolean list folds. -/
theorem all_true_of_mem {α : Type*} (f : α → Bool) (xs : List α)
    (h : xs.all f = true) {x : α} (hx : x ∈ xs) : f x = true := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 hx

/-- A failed local check or exhausted depth returns false. A successful leaf
    closes the state; otherwise every listed successor must close. -/
def close (leafOK : State → Bool) (children : State → Option (List State)) :
    ℕ → State → Bool
  | 0, _ => false
  | fuel + 1, s =>
      if leafOK s then true
      else match children s with
        | none => false
        | some cs => cs.all (close leafOK children fuel)

/-- The finite evaluator cannot certify a counterexample once the two local
    mathematical interfaces have been proved. This theorem does not assume
    that those interfaces hold for any particular numerical implementation. -/
theorem close_sound
    (Bad : State → Prop)
    (leafOK : State → Bool) (children : State → Option (List State))
    (leaf_sound : ∀ s, leafOK s = true → ¬ Bad s)
    (step_sound : ∀ s cs, children s = some cs → Bad s →
      ∃ t ∈ cs, Bad t) :
    ∀ fuel s, close leafOK children fuel s = true → ¬ Bad s := by
  intro fuel
  induction fuel with
  | zero =>
    intro s h
    simp [close] at h
  | succ fuel ih =>
    intro s h bad
    by_cases leaf : leafOK s = true
    · exact leaf_sound s leaf bad
    · cases next : children s with
      | none => simp [close, leaf, next] at h
      | some cs =>
        have accepted : cs.all (close leafOK children fuel) = true := by
          simpa [close, leaf, next] using h
        obtain ⟨t, ht, counterexample⟩ := step_sound s cs next bad
        exact ih t (all_true_of_mem _ _ accepted ht) counterexample

end FleetCertificate

#print axioms FleetCertificate.close_sound

/- Component: certificate/CertificateEngine.lean -/

/- Requires CertificateCore.lean earlier in the combined research/submission
   source. Every evaluator below is ordinary Lean code; no native proof axiom,
   external computation, or claimed target theorem is used. -/
namespace FleetCertificate

/-- A bounded search stops at the first index it cannot rule out. Exhausting
    fuel also stops conservatively. -/
def scan (excluded : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, start => start
  | fuel + 1, start =>
      if excluded start then scan excluded fuel (start + 1) else start

theorem scan_ge (excluded : ℕ → Bool) (fuel start : ℕ) :
    start ≤ scan excluded fuel start := by
  induction fuel generalizing start with
  | zero => simp [scan]
  | succ fuel ih =>
    by_cases h : excluded start = true
    · simpa [scan, h] using (Nat.le_succ start).trans (ih (start + 1))
    · simp [scan, h]

theorem scan_le (excluded : ℕ → Bool) (fuel start actual : ℕ)
    (lower : start ≤ actual) (live : excluded actual = false) :
    scan excluded fuel start ≤ actual := by
  induction fuel generalizing start with
  | zero => simpa [scan] using lower
  | succ fuel ih =>
    by_cases h : excluded start = true
    · have different : start ≠ actual := by
        intro eq
        subst actual
        simp [h] at live
      have next : start + 1 ≤ actual := by omega
      simpa [scan, h] using ih (start + 1) next
    · simpa [scan, h] using lower

theorem scan_excludes_below (excluded : ℕ → Bool) (fuel start n : ℕ)
    (lower : start ≤ n) (upper : n < scan excluded fuel start) :
    excluded n = true := by
  induction fuel generalizing start with
  | zero => simp [scan] at upper; omega
  | succ fuel ih =>
    by_cases h : excluded start = true
    · by_cases eq : n = start
      · simpa [eq] using h
      · apply ih (start + 1) (by omega)
        simpa [scan, h] using upper
    · simp [scan, h] at upper
      omega

def scanLimit : ℕ := 2 ^ 50
def exponentLimit : ℕ := 60

def dyadicIndex (composite : ℕ → Bool) (d N : ℕ) : ℕ :=
  scan (fun a => decide (d * 2 ^ a - 1 < N) ||
    (decide (d * 2 ^ a - 1 < scanLimit) && composite (d * 2 ^ a - 1))) 100 1

def dyadicFloor (composite : ℕ → Bool) (d N : ℕ) : ℕ :=
  d * 2 ^ dyadicIndex composite d N - 1

def parentIndex (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  scan (fun k => decide (2 * k * r - 1 < scanLimit) &&
    composite (2 * k * r - 1)) 40 1

def parentFloor (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  2 * parentIndex composite r * r - 1

theorem composite_false_of_prime (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (r : ℕ) (prime : r.Prime) :
    composite r = false := by
  cases h : composite r with
  | false => rfl
  | true => exact False.elim (sound r h prime)

/-- An actual prime dyadic candidate is never skipped by the floor scan. -/
theorem dyadicIndex_le (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (d N a : ℕ)
    (positive : 1 ≤ a) (large : N ≤ d * 2 ^ a - 1)
    (prime : (d * 2 ^ a - 1).Prime) : dyadicIndex composite d N ≤ a := by
  have live := composite_false_of_prime composite sound (d * 2 ^ a - 1) prime
  apply scan_le _ 100 1 a positive
  simp [live, not_lt.mpr large]

theorem dyadicFloor_le (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (d N a : ℕ)
    (positive : 1 ≤ a) (large : N ≤ d * 2 ^ a - 1)
    (prime : (d * 2 ^ a - 1).Prime) :
    dyadicFloor composite d N ≤ d * 2 ^ a - 1 := by
  have index := dyadicIndex_le composite sound d N a positive large prime
  have powers := Nat.pow_le_pow_right (by decide : 0 < 2) index
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left d powers) 1

theorem parentIndex_ge (composite : ℕ → Bool) (r : ℕ) :
    1 ≤ parentIndex composite r := scan_ge _ 40 1

theorem parentIndex_excludes (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime) (r k : ℕ)
    (positive : 1 ≤ k) (before : k < parentIndex composite r) :
    ¬ (2 * k * r - 1).Prime := by
  have excluded := scan_excludes_below
    (fun j => decide (2 * j * r - 1 < scanLimit) && composite (2 * j * r - 1))
    40 1 k positive before
  simp only [Bool.and_eq_true] at excluded
  exact sound _ excluded.2

/-- All subproducts of the prime-token list. Repetitions are removed only
    after enumeration; no factorization of the potentially huge budget occurs. -/
def divisorList : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => divisorList ps ++ (divisorList ps).map (fun d => p * d)

theorem divisorList_complete (ps : List ℕ)
    (primes : ∀ p ∈ ps, p.Prime) {d : ℕ} (hd : d ∣ ps.prod) :
    d ∈ divisorList ps := by
  induction ps generalizing d with
  | nil =>
    have one : d = 1 := Nat.dvd_one.mp hd
    simp [divisorList, one]
  | cons p ps ih =>
    have pp := primes p (by simp)
    have rest : ∀ q ∈ ps, q.Prime := fun q hq => primes q (by simp [hq])
    change d ∣ p * ps.prod at hd
    by_cases hpd : p ∣ d
    · obtain ⟨a, rfl⟩ := hpd
      have ha : a ∣ ps.prod := Nat.dvd_of_mul_dvd_mul_left pp.pos hd
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a, ih rest ha, rfl⟩))
    · have co : d.Coprime p := (pp.coprime_iff_not_dvd.mpr hpd).symm
      have smaller : d ∣ ps.prod := co.dvd_of_dvd_mul_left hd
      exact List.mem_append.mpr (Or.inl (ih rest smaller))

/-- A proposed residual token list. Its product and membership properties are
    checked before any recursive branch can be accepted. -/
def removeCost : ℕ → List ℕ → List ℕ
  | _, [] => []
  | d, p :: ps =>
      if 1 < p ∧ d % p = 0 then removeCost (d / p) ps
      else p :: removeCost d ps

structure Choice where
  oddPart : ℕ
  dyadicExponent : ℕ
  deriving DecidableEq, Repr

def Choice.value (c : Choice) : ℕ := c.oddPart * 2 ^ c.dyadicExponent - 1
def Choice.rest (c : Choice) (s : State) : List ℕ := removeCost c.oddPart s.tokens
def Choice.child (c : Choice) (s : State) : State :=
  { tokens := c.value :: c.rest s
    exponent := s.exponent + c.dyadicExponent
    lower := c.value + 1 }

def cutoff (s : State) : ℕ :=
  ((2 * s.tokens.length + 4) * s.needDen) / (s.needNum - s.needDen) +
    2 * s.tokens.length + 4

/-- Enumerate only dyadic candidates in the numerical interval. In particular
    a divisor already larger than the cutoff stops immediately. -/
def choiceRange (d N U : ℕ) : ℕ → ℕ → List Choice
  | 0, _ => []
  | fuel + 1, a =>
      if d * 2 ^ a - 1 ≤ U then
        let rest := choiceRange d N U fuel (a + 1)
        if N ≤ d * 2 ^ a - 1 then ⟨d, a⟩ :: rest else rest
      else []

theorem choiceRange_complete (d N U fuel start a : ℕ)
    (starts : start ≤ a) (ends : a < start + fuel)
    (lower : N ≤ d * 2 ^ a - 1) (upper : d * 2 ^ a - 1 ≤ U) :
    (⟨d, a⟩ : Choice) ∈ choiceRange d N U fuel start := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    have powers := Nat.pow_le_pow_right (by decide : 0 < 2) starts
    have smaller := Nat.sub_le_sub_right (Nat.mul_le_mul_left d powers) 1
    have in_upper : d * 2 ^ start - 1 ≤ U := smaller.trans upper
    by_cases same : a = start
    · subst a
      simp [choiceRange, in_upper, lower]
    · have tail : (⟨d, a⟩ : Choice) ∈ choiceRange d N U fuel (start + 1) :=
        ih (start + 1) (by omega) (by omega)
      by_cases in_lower : N ≤ d * 2 ^ start - 1
      · simp [choiceRange, in_upper, in_lower, tail]
      · simpa [choiceRange, in_upper, in_lower] using tail

def rawChoices (s : State) : List Choice :=
  (divisorList s.tokens).eraseDups.flatMap (fun d =>
    choiceRange d s.lower (cutoff s) exponentLimit 1)

theorem rawChoices_complete (s : State) (d a : ℕ)
    (hd : d ∈ divisorList s.tokens) (ha : 0 < a) (hb : a ≤ exponentLimit)
    (lower : s.lower ≤ d * 2 ^ a - 1) (upper : d * 2 ^ a - 1 ≤ cutoff s) :
    (⟨d, a⟩ : Choice) ∈ rawChoices s := by
  apply List.mem_flatMap.mpr
  refine ⟨d, ?_, ?_⟩
  · simpa using hd
  · exact choiceRange_complete d s.lower (cutoff s) exponentLimit 1 a
      (by omega) (by omega) lower upper

def choiceActive (composite : ℕ → Bool) (s : State) (c : Choice) : Bool :=
  decide (s.lower ≤ c.value ∧ c.value ≤ cutoff s ∧ composite c.value = false ∧
    2 ^ (s.exponent + c.dyadicExponent) * c.oddPart < 9 * s.budget * c.value)

def choiceValid (s : State) (c : Choice) : Bool :=
  decide (0 < c.oddPart ∧ 0 < c.dyadicExponent ∧
    c.oddPart * (c.rest s).prod = s.budget ∧
    s.exponent + c.dyadicExponent ≤ huge) &&
  (c.rest s).all (fun q => decide (q ∈ s.tokens))

def stepGate (s : State) : Bool :=
  decide (s.needDen < s.needNum ∧ cutoff s + 1 < 2 ^ exponentLimit ∧
    cutoff s < huge ∧ 3 < s.lower)

def branchChecks (composite : ℕ → Bool) (s : State) : Bool :=
  stepGate s && (rawChoices s).all (fun c =>
    if choiceActive composite s c then choiceValid s c else true)

def childList (composite : ℕ → Bool) (s : State) : List State :=
  ((rawChoices s).filter (choiceActive composite s)).map (fun c => c.child s)

def children (composite : ℕ → Bool) (s : State) : Option (List State) :=
  if branchChecks composite s then some (childList composite s) else none

theorem children_checks (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) : branchChecks composite s = true := by
  by_cases checks : branchChecks composite s = true
  · exact checks
  · simp [children, checks] at h

theorem children_list (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) : childList composite s = cs := by
  have checks := children_checks composite s cs h
  simpa [children, checks] using h

theorem children_gate (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) : stepGate s = true := by
  have checked := children_checks composite s cs h
  simp only [branchChecks, Bool.and_eq_true] at checked
  exact checked.1

theorem choice_valid_of_children (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) (c : Choice) (hc : c ∈ rawChoices s)
    (active : choiceActive composite s c = true) : choiceValid s c = true := by
  have checked := children_checks composite s cs h
  simp only [branchChecks, Bool.and_eq_true] at checked
  have row := all_true_of_mem _ _ checked.2 hc
  simpa [active] using row

theorem choice_child_mem (composite : ℕ → Bool) (s : State) (cs : List State)
    (h : children composite s = some cs) (c : Choice) (hc : c ∈ rawChoices s)
    (active : choiceActive composite s c = true) : c.child s ∈ cs := by
  rw [← children_list composite s cs h]
  apply List.mem_map.mpr
  exact ⟨c, List.mem_filter.mpr ⟨hc, active⟩, rfl⟩

theorem choice_valid_facts (s : State) (c : Choice) (h : choiceValid s c = true) :
    0 < c.oddPart ∧ 0 < c.dyadicExponent ∧
    c.oddPart * (c.rest s).prod = s.budget ∧
    s.exponent + c.dyadicExponent ≤ huge ∧
    (∀ q ∈ c.rest s, q ∈ s.tokens) := by
  have parts := h
  simp only [choiceValid, Bool.and_eq_true] at parts
  have numeric : 0 < c.oddPart ∧ 0 < c.dyadicExponent ∧
      c.oddPart * (c.rest s).prod = s.budget ∧
      s.exponent + c.dyadicExponent ≤ huge := of_decide_eq_true parts.1
  refine ⟨numeric.1, numeric.2.1, numeric.2.2.1, numeric.2.2.2, ?_⟩
  intro q hq
  exact of_decide_eq_true (all_true_of_mem _ _ parts.2 hq)

end FleetCertificate

#print axioms FleetCertificate.choice_valid_facts

/- Component: certificate/CertificateBounds.lean -/

/- Requires CertificateCore and CertificateEngine earlier in the combined
   source. The arithmetic checks below are executable, but their mathematical
   connection to terminal forests must still be supplied to close_sound. -/
namespace FleetCertificate

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem ceilDiv_cover (a b : ℕ) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have remainder := Nat.mod_lt (a + b - 1) hb
  have division := Nat.mod_add_div (a + b - 1) b
  rw [Nat.mul_comm b ((a + b - 1) / b)] at division
  have positive : 1 ≤ a + b := by omega
  have cancel := Nat.sub_add_cancel positive
  unfold ceilDiv
  omega

def lookup : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | k, (a, b) :: rest => if k = a then b else lookup k rest

/-- Retain subproduct enumeration order. The historical API name is kept;
    potentialChecks validates every divisor transition independently. No
    well-founded sort is used during kernel reduction. -/
def sortedDivisors (s : State) : List ℕ :=
  (divisorList s.tokens).eraseDups

def chargeNum (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  (r + 1) * (parentFloor composite r + 1)

def chargeDen (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  r * (parentFloor composite r - 1)

def roundedCharge (composite : ℕ → Bool) (r : ℕ) : ℕ :=
  ceilDiv (scale * chargeNum composite r) (chargeDen composite r)

def chargeCheck (composite : ℕ → Bool) (r C : ℕ) : Bool :=
  decide (1 < r ∧ 0 < chargeDen composite r ∧
    scale * chargeNum composite r ≤ C * chargeDen composite r)

def makePrices (composite : ℕ → Bool) (s : State) (ds : List ℕ) : List (ℕ × ℕ) :=
  ds.map (fun d => (d, if 1 < d then roundedCharge composite (dyadicFloor composite d s.lower)
    else scale))

def priceChecks (composite : ℕ → Bool) (s : State) (ds : List ℕ)
    (C : ℕ → ℕ) : Bool :=
  ds.all (fun d => if 1 < d then chargeCheck composite (dyadicFloor composite d s.lower) (C d)
    else true)

def nextPotential (ds : List ℕ) (C : ℕ → ℕ) (prior : List (ℕ × ℕ)) (e : ℕ) : ℕ :=
  ds.foldl (fun B d => if 1 < d ∧ d ∣ e then
    max B (ceilDiv (C d * lookup (e / d) prior) scale) else B) scale

/-- The generation routine is deliberately separate from validation. A bug
    in sorting or generation cannot bypass the checked inequalities below. -/
def makePotentials (ds : List ℕ) (C : ℕ → ℕ) : List (ℕ × ℕ) :=
  ds.foldl (fun prior e => (e, nextPotential ds C prior e) :: prior) []

def potentialChecks (ds : List ℕ) (C B : ℕ → ℕ) : Bool :=
  ds.all (fun e => decide (scale ≤ B e) &&
    ds.all (fun d => decide (1 < d ∧ d ∣ e → C d * B (e / d) ≤ scale * B e)))

/-- Every scalar divisor transition required by DivisorKnapsack follows from
    the finite Boolean table, once divisor enumeration is known complete. -/
theorem potentialChecks_sound (D : ℕ) (ds : List ℕ) (C B : ℕ → ℕ)
    (complete : ∀ e : ℕ, e ∣ D → e ∈ ds)
    (h : potentialChecks ds C B = true) :
    (∀ e : ℕ, e ∣ D → scale ≤ B e) ∧
    (∀ e : ℕ, e ∣ D → ∀ d : ℕ, 1 < d → d ∣ e →
      C d * B (e / d) ≤ scale * B e) := by
  constructor
  · intro e he
    have row := all_true_of_mem _ _ h (complete e he)
    simp only [Bool.and_eq_true] at row
    exact of_decide_eq_true row.1
  · intro e he d hd de
    have row := all_true_of_mem _ _ h (complete e he)
    simp only [Bool.and_eq_true] at row
    have entry := all_true_of_mem _ _ row.2 (complete d (de.trans he))
    have implication : 1 < d ∧ d ∣ e → C d * B (e / d) ≤ scale * B e :=
      of_decide_eq_true entry
    exact implication ⟨hd, de⟩

theorem priceChecks_sound (composite : ℕ → Bool) (s : State) (ds : List ℕ)
    (C : ℕ → ℕ) (h : priceChecks composite s ds C = true)
    (d : ℕ) (hd : d ∈ ds) (nontrivial : 1 < d) :
    chargeCheck composite (dyadicFloor composite d s.lower) (C d) = true := by
  have row := all_true_of_mem _ _ h hd
  simpa [nontrivial] using row

def smallPureExponents : List ℕ := [2, 3, 5, 7, 13, 17, 19, 31]

def smallPureCheck (composite : ℕ → Bool) : Bool :=
  (List.range 61).all (fun a =>
    if 2 ≤ a ∧ a ∉ smallPureExponents then composite (2 ^ a - 1) else true)

theorem smallPureCheck_sound (composite : ℕ → Bool)
    (sound : ∀ n, composite n = true → ¬ n.Prime)
    (h : smallPureCheck composite = true) (a : ℕ) (ha : 2 ≤ a)
    (upper : a < 61) (omitted : a ∉ smallPureExponents) :
    ¬ (2 ^ a - 1).Prime := by
  apply sound
  have entry := all_true_of_mem _ _ h (List.mem_range.mpr upper)
  simpa [ha, omitted] using entry

def purePriceChecks (composite : ℕ → Bool) (N : ℕ) : Bool :=
  smallPureExponents.all (fun a =>
    if N ≤ 2 ^ a - 1 then chargeCheck composite (2 ^ a - 1) (roundedCharge composite (2 ^ a - 1))
    else true)

/-- For all exponents a≥61 the generic reciprocal-loss cap is
    2^59/(2^59-1). This deliberately includes even exponents as well. -/
def roundedPureTail : ℕ := ceilDiv (scale * 2 ^ 59) (2 ^ 59 - 1)

def roundedPureFinite (composite : ℕ → Bool) (N : ℕ) : ℕ :=
  smallPureExponents.foldl (fun B a => if N ≤ 2 ^ a - 1 then
    ceilDiv (B * roundedCharge composite (2 ^ a - 1)) scale else B) scale

def roundedPure (composite : ℕ → Bool) (N : ℕ) : ℕ :=
  ceilDiv (roundedPureFinite composite N * roundedPureTail) scale

structure BoundsPacket where
  divisors : List ℕ
  prices : List (ℕ × ℕ)
  potentials : List (ℕ × ℕ)
  pure : ℕ
  combined : ℕ
  deriving Repr

def makeBounds (composite : ℕ → Bool) (s : State) : BoundsPacket :=
  let ds := sortedDivisors s
  let prices := makePrices composite s ds
  let potentials := makePotentials ds (fun d => lookup d prices)
  let pure := roundedPure composite s.lower
  { divisors := ds
    prices := prices
    potentials := potentials
    pure := pure
    combined := ceilDiv (lookup s.budget potentials * pure) scale }

def leafOK (composite : ℕ → Bool) (s : State) : Bool :=
  let p := makeBounds composite s
  smallPureCheck composite &&
    priceChecks composite s p.divisors (fun d => lookup d p.prices) &&
    potentialChecks p.divisors (fun d => lookup d p.prices) (fun e => lookup e p.potentials) &&
    purePriceChecks composite s.lower &&
    decide (p.combined * s.needDen < scale * s.needNum)

def search (composite : ℕ → Bool) (fuel : ℕ) (s : State) : Bool :=
  close (leafOK composite) (children composite) fuel s

def no383Initial : State := ⟨[3, 3, 3, 3, 31, 47, 127], 27, 414⟩
def with281Initial : State := ⟨[3, 3, 3, 31, 127, 281], 28, 681⟩

end FleetCertificate

#print axioms FleetCertificate.priceChecks_sound

/- Component: certificate/CertificateLinear.lean -/

/- Linear token cap, using singleton dyadic prices and the global smallest
   token for all other costs. No divisor enumeration or factorization is
   evaluated by the checker. Requires Core, Engine and Bounds. -/
namespace FleetCertificate

def linearMinimum : List ℕ → ℕ
  | [] => 1
  | q :: qs => qs.foldl min q

def linearLower (N m q : ℕ) : ℕ := max N (2 * q * m - 1)

def linearIncrement (composite : ℕ → Bool) (N m q : ℕ) : ℕ :=
  max (roundedCharge composite (dyadicFloor composite q N) - scale)
    (ceilDiv scale (linearLower N m q - 1))

/-- Only the independently checked inequalities, not the proposal formula or
    minimum implementation, are used in the mathematical argument. -/
def linearChecks (composite : ℕ → Bool) (s : State) (m : ℕ) (W : ℕ → ℕ) : Bool :=
  s.tokens.all (fun q => decide (m ≤ q) &&
    chargeCheck composite (dyadicFloor composite q s.lower) (scale + W q) &&
    decide (scale ≤ W q * (linearLower s.lower m q - 1)))

theorem linearChecks_sound (composite : ℕ → Bool) (s : State) (m : ℕ) (W : ℕ → ℕ)
    (checks : linearChecks composite s m W = true) (q : ℕ) (hq : q ∈ s.tokens) :
    m ≤ q ∧ chargeCheck composite (dyadicFloor composite q s.lower) (scale + W q) = true ∧
      scale ≤ W q * (linearLower s.lower m q - 1) := by
  have entry := all_true_of_mem _ _ checks hq
  have row : decide (m ≤ q) = true ∧
      chargeCheck composite (dyadicFloor composite q s.lower) (scale + W q) = true ∧
      decide (scale ≤ W q * (linearLower s.lower m q - 1)) = true := by
    simpa only [Bool.and_eq_true, and_assoc] using entry
  exact ⟨of_decide_eq_true row.1, row.2.1, of_decide_eq_true row.2.2⟩

def linearWeights (composite : ℕ → Bool) (s : State) (m : ℕ) : List (ℕ × ℕ) :=
  s.tokens.map (fun q => (q, linearIncrement composite s.lower m q))

def linearRounded (ps : List ℕ) (W : ℕ → ℕ) : ℕ :=
  ps.foldl (fun B q => ceilDiv (B * (scale + W q)) scale) scale

def leafOKLinear (composite : ℕ → Bool) (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let weights := linearWeights composite s m
  let W := fun q => lookup q weights
  let nonpure := linearRounded s.tokens W
  let pure := roundedPure composite s.lower
  let combined := ceilDiv (nonpure * pure) scale
  smallPureCheck composite && linearChecks composite s m W &&
    purePriceChecks composite s.lower &&
    decide (combined * s.needDen < scale * s.needNum)

end FleetCertificate

#print axioms FleetCertificate.linearChecks_sound

/- Component: certificate/CertificateLinearDirect.lean -/

/- Direct linear producer: it evaluates exactly the same integer token bound as
   the checked-row version. A separate theorem proves all the omitted per-row
   checks universally for prime tokens. The small-exponent composite obligation
   is independent of the state and is supplied once to root soundness. -/
namespace FleetCertificate

def leafOKLinearDirect (composite : ℕ → Bool) (s : State) : Bool :=
  let m := linearMinimum s.tokens
  let nonpure := linearRounded s.tokens (linearIncrement composite s.lower m)
  let combined := ceilDiv (nonpure * roundedPure composite s.lower) scale
  decide (combined * s.needDen < scale * s.needNum)

end FleetCertificate

/- Component: certificate/CompactPlan.lean -/

/-!
# Checked preorder search plans

An ordinary list of natural-number opcodes directs a proof search over a stack
of pending states. Code `0` checks the first leaf predicate; `1` checks the
second. Code `k + 2` computes the actual certified children, checks that their
length is `k`, and replaces the current state with all of them. Acceptance
requires both the opcode list and the pending stack to be exhausted together.
No leaf bound is evaluated at a node marked as a branch.
-/

namespace FleetCertificate

def checkPlan {α : Type*} (firstLeaf secondLeaf : α → Bool)
    (children : α → Option (List α)) : List ℕ → List α → Bool
  | [], pending => pending.isEmpty
  | _ :: _, [] => false
  | 0 :: code, s :: pending =>
      if firstLeaf s then checkPlan firstLeaf secondLeaf children code pending else false
  | 1 :: code, s :: pending =>
      if secondLeaf s then checkPlan firstLeaf secondLeaf children code pending else false
  | (k + 2) :: code, s :: pending =>
      match children s with
      | none => false
      | some cs => if cs.length = k then
          checkPlan firstLeaf secondLeaf children code (cs ++ pending) else false

/-- A successful finite plan excludes every semantic counterexample on its
    initial stack. In particular, a plan cannot silently drop a child, and an
    empty child list is accepted only through successful child computation. -/
theorem checkPlan_sound {α : Type*} (Bad : α → Prop) (firstLeaf secondLeaf : α → Bool)
    (children : α → Option (List α))
    (first_sound : ∀ s, firstLeaf s = true → ¬ Bad s)
    (second_sound : ∀ s, secondLeaf s = true → ¬ Bad s)
    (step_sound : ∀ s cs, children s = some cs → Bad s → ∃ t ∈ cs, Bad t) :
    ∀ code pending, checkPlan firstLeaf secondLeaf children code pending = true →
      ∀ s ∈ pending, ¬ Bad s := by
  intro code
  induction code with
  | nil =>
    intro pending accepted
    cases pending with
    | nil => simp
    | cons s pending => simp [checkPlan] at accepted
  | cons op code ih =>
    intro pending accepted
    cases pending with
    | nil => simp
    | cons s pending =>
      cases op with
      | zero =>
        by_cases hit : firstLeaf s = true
        · have rest : checkPlan firstLeaf secondLeaf children code pending = true := by
            simpa [checkPlan, hit] using accepted
          intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact first_sound _ hit
          · exact ih pending rest t ht
        · simp [checkPlan, hit] at accepted
      | succ op =>
        cases op with
        | zero =>
          by_cases hit : secondLeaf s = true
          · have rest : checkPlan firstLeaf secondLeaf children code pending = true := by
              simpa [checkPlan, hit] using accepted
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact second_sound _ hit
            · exact ih pending rest t ht
          · simp [checkPlan, hit] at accepted
        | succ k =>
          cases child : children s with
          | none => simp [checkPlan, child] at accepted
          | some cs =>
            by_cases arity : cs.length = k
            · have rest : checkPlan firstLeaf secondLeaf children code (cs ++ pending) = true := by
                simpa [checkPlan, child, arity] using accepted
              have closed := ih (cs ++ pending) rest
              intro t ht
              rcases List.mem_cons.mp ht with rfl | ht
              · intro bad
                obtain ⟨u, hu, next⟩ := step_sound _ cs child bad
                exact closed u (List.mem_append.mpr (Or.inl hu)) next
              · exact closed t (List.mem_append.mpr (Or.inr ht))
            · simp [checkPlan, child, arity] at accepted

theorem checkPlan_root_sound {α : Type*} (Bad : α → Prop)
    (firstLeaf secondLeaf : α → Bool) (children : α → Option (List α))
    (first_sound : ∀ s, firstLeaf s = true → ¬ Bad s)
    (second_sound : ∀ s, secondLeaf s = true → ¬ Bad s)
    (step_sound : ∀ s cs, children s = some cs → Bad s → ∃ t ∈ cs, Bad t)
    (code : List ℕ) (root : α)
    (accepted : checkPlan firstLeaf secondLeaf children code [root] = true) : ¬ Bad root :=
  checkPlan_sound Bad firstLeaf secondLeaf children first_sound second_sound step_sound
    code [root] accepted root List.mem_cons_self

end FleetCertificate

#print axioms FleetCertificate.checkPlan_root_sound

/- Component: mathematics/LeanCompositeOracle.lean -/

/-! UNCOMPILED DRAFT. Sound composite screening for the force383 certificate.
The bounded binary exponentiation uses structural recursion on64, so kernel
evaluation never recurses on the potentially huge exponent itself. -/

namespace W20CompositeOracle

/-- Binary modular exponentiation with an explicit recursion budget. -/
def modPow : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
      if e = 0 then 1 % m else
        let q := modPow fuel a (e / 2) m
        if e % 2 = 0 then (q * q) % m else (q * q * a) % m

theorem modPow_eq (fuel a e m : ℕ) (h : e < 2 ^ fuel) :
    modPow fuel a e m = a ^ e % m := by
  induction fuel generalizing e with
  | zero =>
      have he : e = 0 := by simpa using h
      subst e
      rfl
  | succ fuel ih =>
      by_cases hz : e = 0
      · subst e
        simp [modPow]
      · have hhalf : e / 2 < 2 ^ fuel := by
          rw [pow_succ] at h
          omega
        have hrec := ih (e / 2) hhalf
        by_cases heven : e % 2 = 0
        · have he : e / 2 + e / 2 = e := by omega
          have hp : a ^ e = a ^ (e / 2) * a ^ (e / 2) := by
            calc
              a ^ e = a ^ (e / 2 + e / 2) := congrArg (fun k : ℕ => a ^ k) he.symm
              _ = _ := pow_add a (e / 2) (e / 2)
          simp only [modPow, if_neg hz, if_pos heven, hrec]
          rw [hp]
          simp only [Nat.mul_mod, Nat.mod_mod]
        · have he : e / 2 + e / 2 + 1 = e := by omega
          have hp : a ^ e = a ^ (e / 2) * a ^ (e / 2) * a := by
            calc
              a ^ e = a ^ (e / 2 + e / 2 + 1) := congrArg (fun k : ℕ => a ^ k) he.symm
              _ = _ := by rw [pow_succ, pow_add]
          simp only [modPow, if_neg hz, if_neg heven, hrec]
          rw [hp]
          simp only [Nat.mul_mod, Nat.mod_mod]

theorem fermat_mod (n a : ℕ) (hp : n.Prime) : a ^ n % n = a % n := by
  let : Fact n.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff' (a ^ n) a n).mp
  simpa only [Nat.cast_pow] using (ZMod.pow_card (a : ZMod n))

def properFactor (n d : ℕ) : Bool := decide (1 < d ∧ d < n ∧ n % d = 0)

theorem properFactor_sound {n d : ℕ} (h : properFactor n d = true) : ¬ n.Prime := by
  have hd : 1 < d ∧ d < n ∧ n % d = 0 := of_decide_eq_true h
  intro hp
  have hdiv : d ∣ n := Nat.dvd_of_mod_eq_zero hd.2.2
  rcases hp.eq_one_or_self_of_dvd d hdiv with he | he <;> omega

/-- The last nine factors cover the only observed base-two pseudoprimes not
already covered by the small-factor prefix. Each use rechecks divisibility. -/
def trialFactors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
   59, 61, 67, 71, 73, 79, 83, 89, 97,
   157, 733, 233, 223, 13367, 431, 2351, 6361, 179951]

def trialComposite (n : ℕ) : Bool := trialFactors.any (properFactor n)

theorem trialComposite_sound {n : ℕ} (h : trialComposite n = true) : ¬ n.Prime := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  exact properFactor_sound hd

/-- Values beyond64 bits remain unknown to this screen. -/
def fermatComposite (n : ℕ) : Bool :=
  decide (n < 2 ^ 64) && decide (modPow 64 2 n n ≠ 2 % n)

theorem fermatComposite_sound {n : ℕ} (h : fermatComposite n = true) : ¬ n.Prime := by
  have hh : decide (n < 2 ^ 64) = true ∧
      decide (modPow 64 2 n n ≠ 2 % n) = true := by
    simpa only [fermatComposite, Bool.and_eq_true] using h
  have hn : n < 2 ^ 64 := of_decide_eq_true hh.1
  have hne : modPow 64 2 n n ≠ 2 % n := of_decide_eq_true hh.2
  intro hp
  exact hne ((modPow_eq 64 2 n n hn).trans (fermat_mod n 2 hp))

def isComposite (n : ℕ) : Bool := trialComposite n || fermatComposite n

theorem isComposite_sound {n : ℕ} (h : isComposite n = true) : ¬ n.Prime := by
  have hh : trialComposite n = true ∨ fermatComposite n = true := by
    simpa only [isComposite, Bool.or_eq_true] using h
  rcases hh with h | h
  · exact trialComposite_sound h
  · exact fermatComposite_sound h

end W20CompositeOracle

#print axioms W20CompositeOracle.isComposite_sound

namespace FleetOddTerminalCost
def oddCost (r : ℕ) : ℕ := (r+1)/2^(r+1).factorization 2
end FleetOddTerminalCost

namespace FleetCertificate
def State.need (s : State) : ℚ := (s.needNum : ℚ) / s.needDen
def linearWeight (W : ℕ → ℕ) (q : ℕ) : ℚ := ((scale + W q : ℕ) : ℚ) / scale
def windowParentRow (composite : ℕ → Bool) (s : State) (T m : ℕ) (c : Choice) : Bool :=
  (List.range (T / (2 * c.value) + 1)).all (fun k =>
    if 0 < k ∧ 2 * k * c.value - 1 < T then
      composite (2 * k * c.value - 1) ||
        decide (k < m ∧ ¬ c.oddPart * FleetOddTerminalCost.oddCost (k - 1) ∣ s.budget)
    else true)

def windowParentChecks (composite : ℕ → Bool) (s : State) (T m : ℕ) : Bool :=
  ((rawChoices s).filter (choiceActive composite s)).all (fun c =>
    if c.value < T then windowParentRow composite s T m c else true)


end FleetCertificate





/-!
# Separable prime-token product bounds

The factorization lists in this file are used only in the generic mathematical
argument. A numerical checker may supply an explicit list of prime tokens whose
product is the cost, using `primeWeight_eq_of_prime_tokens` to avoid computing
the factorization of any large integer.
-/

open scoped BigOperators

namespace FleetSeparableTokenBound

def primeWeight (weight : ℕ → ℚ) (n : ℕ) : ℚ :=
  (n.primeFactorsList.map weight).prod

theorem list_prod_one_le (weight : ℕ → ℚ) (one : ∀ q, 1 ≤ weight q)
    (ps : List ℕ) : 1 ≤ (ps.map weight).prod := by
  induction ps with
  | nil => simp
  | cons q ps ih =>
    simp only [List.map_cons, List.prod_cons]
    calc
      1 ≤ (ps.map weight).prod := ih
      _ = 1 * (ps.map weight).prod := (one_mul _).symm
      _ ≤ weight q * (ps.map weight).prod :=
        mul_le_mul_of_nonneg_right (one q) (le_trans (by norm_num) ih)

theorem primeWeight_one_le (weight : ℕ → ℚ) (one : ∀ q, 1 ≤ weight q)
    (n : ℕ) : 1 ≤ primeWeight weight n :=
  list_prod_one_le weight one n.primeFactorsList

theorem primeWeight_mul (weight : ℕ → ℚ) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    primeWeight weight (a * b) = primeWeight weight a * primeWeight weight b := by
  unfold primeWeight
  calc
    ((a * b).primeFactorsList.map weight).prod =
        ((a.primeFactorsList ++ b.primeFactorsList).map weight).prod :=
      ((Nat.perm_primeFactorsList_mul ha hb).map weight).prod_eq
    _ = (a.primeFactorsList.map weight).prod * (b.primeFactorsList.map weight).prod := by
      rw [List.map_append, List.prod_append]

/-- An explicit prime-token representation may replace factorization in every
    executable certificate. Repetitions in `ps` are allowed. -/
theorem primeWeight_eq_of_prime_tokens (weight : ℕ → ℚ) (ps : List ℕ) (n : ℕ)
    (product : ps.prod = n) (primes : ∀ q ∈ ps, q.Prime) :
    primeWeight weight n = (ps.map weight).prod := by
  exact ((Nat.primeFactorsList_unique product primes).map weight).prod_eq.symm

theorem primeWeight_mono_of_dvd (weight : ℕ → ℚ) (one : ∀ q, 1 ≤ weight q)
    {a b : ℕ} (divides : a ∣ b) (positive : 0 < b) :
    primeWeight weight a ≤ primeWeight weight b := by
  obtain ⟨c, rfl⟩ := divides
  have az : a ≠ 0 := by
    intro zero
    simpa [zero] using positive
  have cz : c ≠ 0 := by
    intro zero
    simpa [zero] using positive
  rw [primeWeight_mul weight az cz]
  have nonnegative : 0 ≤ primeWeight weight a :=
    le_trans (by norm_num) (primeWeight_one_le weight one a)
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (primeWeight_one_le weight one c) nonnegative

theorem primeWeight_prod (weight : ℕ → ℚ) (E : Finset ℕ) (cost : ℕ → ℕ) :
    (∀ r ∈ E, 0 < cost r) →
      primeWeight weight (∏ r ∈ E, cost r) = ∏ r ∈ E, primeWeight weight (cost r) := by
  classical
  induction E using Finset.induction_on with
  | empty => intro _; simp [primeWeight]
  | @insert a E absent ih =>
    intro positive
    have apos : 0 < cost a := positive a (Finset.mem_insert_self a E)
    have rest : ∀ r ∈ E, 0 < cost r :=
      fun r hr => positive r (Finset.mem_insert_of_mem hr)
    have product_pos : 0 < ∏ r ∈ E, cost r := Finset.prod_pos rest
    simp only [Finset.prod_insert absent]
    rw [primeWeight_mul weight apos.ne' product_pos.ne', ih rest]

theorem prime_tokens_prod_pos (ps : List ℕ) :
    (∀ q ∈ ps, q.Prime) → 0 < ps.prod := by
  induction ps with
  | nil => intro _; simp
  | cons q ps ih =>
    intro primes
    exact Nat.mul_pos (primes q (by simp)).pos
      (ih (fun r hr => primes r (by simp [hr])))

/-- Each terminal charge can be paid by the weights of its prime-factor tokens.
    Divisibility of the total cost prevents any token from being overspent. -/
theorem prod_le_token_product (ps : List ℕ) (primes : ∀ q ∈ ps, q.Prime)
    (weight : ℕ → ℚ) (one : ∀ q, 1 ≤ weight q)
    (E : Finset ℕ) (cost : ℕ → ℕ) (charge : ℕ → ℚ)
    (large : ∀ r ∈ E, 1 < cost r)
    (nonnegative : ∀ r ∈ E, 0 ≤ charge r)
    (covered : ∀ r ∈ E, charge r ≤ primeWeight weight (cost r))
    (budget : (∏ r ∈ E, cost r) ∣ ps.prod) :
    (∏ r ∈ E, charge r) ≤ (ps.map weight).prod := by
  calc
    (∏ r ∈ E, charge r) ≤ ∏ r ∈ E, primeWeight weight (cost r) :=
      Finset.prod_le_prod nonnegative covered
    _ = primeWeight weight (∏ r ∈ E, cost r) :=
      (primeWeight_prod weight E cost (fun r hr => Nat.zero_lt_one.trans (large r hr))).symm
    _ ≤ primeWeight weight ps.prod :=
      primeWeight_mono_of_dvd weight one budget (prime_tokens_prod_pos ps primes)
    _ = (ps.map weight).prod := primeWeight_eq_of_prime_tokens weight ps ps.prod rfl primes

theorem list_sum_nonneg {α : Type*} (x : α → ℚ) (nonnegative : ∀ q, 0 ≤ x q)
    (xs : List α) : 0 ≤ (xs.map x).sum := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (nonnegative q) ih

/-- Additive coverage is a sufficient, inexpensive check for a multiplicative
    token price. The omitted cross terms are all nonnegative. -/
theorem one_add_sum_le_prod {α : Type*} (x : α → ℚ) (nonnegative : ∀ q, 0 ≤ x q)
    (xs : List α) :
    1 + (xs.map x).sum ≤ (xs.map (fun q => 1 + x q)).prod := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have cross : 0 ≤ x q * (xs.map x).sum :=
      mul_nonneg (nonnegative q) (list_sum_nonneg x nonnegative xs)
    calc
      1 + (x q + (xs.map x).sum) ≤
          1 + (x q + (xs.map x).sum) + x q * (xs.map x).sum :=
        le_add_of_nonneg_right cross
      _ = (1 + x q) * (1 + (xs.map x).sum) := by ring
      _ ≤ (1 + x q) * (xs.map (fun r => 1 + x r)).prod :=
        mul_le_mul_of_nonneg_left ih (add_nonneg (by norm_num) (nonnegative q))

end FleetSeparableTokenBound



/- Executable simultaneous terminal-window search and its generic finite
   completeness theorem. Requires CertificateCore, Engine, Linear, the
   direct-cap price definitions, and WindowParentCheck. -/

namespace FleetCertificate

/-- The skip arm is always present. The take arm only exists when the
    current row is affordable. A malformed emitted child rejects the whole
    parent; a pruned subset contributes no children. -/
def windowSweep {ρ σ β : Type*}
    (prune : List ρ → σ → Bool) (take : ρ → σ → Option σ)
    (finish : σ → Option (List β)) : List ρ → σ → Option (List β)
  | [], acc => if prune [] acc then some [] else finish acc
  | r :: rs, acc =>
    if prune (r :: rs) acc then some [] else
      match windowSweep prune take finish rs acc with
      | none => none
      | some left =>
        match take r acc with
        | none => some left
        | some next =>
          (windowSweep prune take finish rs next).map (fun right => left ++ right)

/-- Every feasible completion follows an actual arm and reaches a certified
    output. The concrete invariant may depend on the as-yet unprocessed rows. -/
theorem windowSweep_complete {ρ σ β : Type*}
    (prune : List ρ → σ → Bool) (take : ρ → σ → Option σ)
    (finish : σ → Option (List β)) (feasible : List ρ → σ → Prop) (goal : β → Prop)
    (keep : ∀ rs acc, feasible rs acc → prune rs acc = false)
    (step : ∀ r rs acc, feasible (r :: rs) acc →
      feasible rs acc ∨ ∃ next, take r acc = some next ∧ feasible rs next)
    (emit : ∀ acc bs, feasible [] acc → finish acc = some bs → ∃ b ∈ bs, goal b) :
    ∀ rs acc bs, feasible rs acc → windowSweep prune take finish rs acc = some bs →
      ∃ b ∈ bs, goal b := by
  intro rows
  induction rows with
  | nil =>
    intro acc bs valid accepted
    exact emit acc bs valid (by simpa [windowSweep,keep [] acc valid] using accepted)
  | cons r rs ih =>
    intro acc bs valid accepted
    have live := keep (r :: rs) acc valid
    cases l : windowSweep prune take finish rs acc with
    | none => simp [windowSweep,live,l] at accepted
    | some left =>
      cases t : take r acc with
      | none =>
        have eq : left = bs := by simpa [windowSweep,live,l,t] using accepted
        subst bs
        rcases step r rs acc valid with skip | ⟨other,take_other,_⟩
        · exact ih acc left skip l
        · simp [t] at take_other
      | some next =>
        cases h : windowSweep prune take finish rs next with
        | none => simp [windowSweep,live,l,t,h] at accepted
        | some right =>
          have eq : left ++ right = bs := by simpa [windowSweep,live,l,t,h] using accepted
          subst bs
          rcases step r rs acc valid with skip | ⟨other,take_other,next_valid⟩
          · obtain ⟨b,hb,hg⟩ := ih acc left skip l
            exact ⟨b,List.mem_append.mpr (Or.inl hb),hg⟩
          · have same : next = other := Option.some.inj (t.symm.trans take_other)
            subst other
            obtain ⟨b,hb,hg⟩ := ih next right next_valid h
            exact ⟨b,List.mem_append.mpr (Or.inr hb),hg⟩

structure WindowRow where
  choice : Choice
  gain : ℚ
  suffix : ℚ
  deriving Repr

structure WindowAcc where
  remaining : ℕ
  selected : List ℕ
  dyadic : ℕ
  abundanceNum : ℕ
  abundanceDen : ℕ
  cap : ℚ
  deriving Repr

/-- The score affects only search order. Smaller values break exact ties in
    precisely the order used by the reference replay. -/
def windowBefore (a b : WindowRow) : Bool :=
  let x := max a.gain a.gain⁻¹
  let y := max b.gain b.gain⁻¹
  decide (y < x ∨ (x = y ∧ a.choice.value ≤ b.choice.value))

def windowInsert (a : WindowRow) : List WindowRow → List WindowRow
  | [] => [a]
  | b :: bs => if windowBefore a b then a :: b :: bs else b :: windowInsert a bs

def windowOrder : List WindowRow → List WindowRow
  | [] => []
  | a :: as => windowInsert a (windowOrder as)

def windowSuffixes : List WindowRow → ℚ × List WindowRow
  | [] => (1,[])
  | a :: as =>
    let next := windowSuffixes as
    let cap := max 1 a.gain * next.1
    (cap,{a with suffix := cap} :: next.2)

def windowTokenTake : ℕ → List ℕ → List ℕ
  | _, [] => []
  | d,q :: qs =>
    if 1 < q ∧ d % q = 0 then q :: windowTokenTake (d / q) qs
    else windowTokenTake d qs

def windowMakeRow (price : ℕ → ℚ) (ps : List ℕ) (c : Choice) : WindowRow :=
  let r := c.value
  let cost := ((windowTokenTake c.oddPart ps).map price).prod
  let gain := (((r : ℚ) + 1) / r) * price r / cost
  ⟨c,gain,1⟩

def windowPrune (need : ℚ) (rows : List WindowRow) (acc : WindowAcc) : Bool :=
  let suffix := match rows with | [] => 1 | a :: _ => a.suffix
  decide (acc.cap * suffix < need)

def windowTake (row : WindowRow) (acc : WindowAcc) : Option WindowAcc :=
  let r := row.choice.value
  let d := row.choice.oddPart
  let lhs := acc.abundanceNum * r
  let rhs := acc.abundanceDen * (r+1)
  if acc.remaining % d = 0 ∧ rhs < lhs then
    some ⟨acc.remaining/d, r :: acc.selected, acc.dyadic + row.choice.dyadicExponent,
      lhs,rhs,acc.cap * row.gain⟩
  else none

def windowFinish (s : State) (T U : ℕ) (acc : WindowAcc) : Option (List State) :=
  if acc.selected.isEmpty && decide (U < T) then some [] else
    let spent := s.budget / acc.remaining
    let rest := removeCost spent s.tokens
    let v := s.exponent + acc.dyadic
    if 0 < acc.remaining ∧ spent * rest.prod = s.budget ∧
        rest.prod = acc.remaining ∧ v ≤ huge then
      some [⟨acc.selected ++ rest,v,T⟩]
    else none

/-- A proposed upper endpoint T is checked, independently of how a producer
    found it. All subsequent computations use finite naturals and rationals.
    The pricing and composite routines can be replaced by extensionally equal
    specializations after the generic proof has been established. -/
def windowChildren (composite : ℕ → Bool) (s : State) (T : ℕ) : Option (List State) :=
  if !stepGate s then none else
    let live := (rawChoices s).filter (choiceActive composite s)
    match live with
    | [] => some []
    | first :: rest =>
      let m := rest.foldl (fun v c => min v c.value) first.value
      let win := live.filter (fun c => decide (c.value < T))
      if !(decide (3 < T ∧ m < T ∧ T ≤ cutoff s + 1 ∧
              s.exponent + (win.map Choice.dyadicExponent).sum ≤ huge) &&
          (decide (T < 2*m) || windowParentChecks composite s T m)) then none else
        let tm := min (linearMinimum s.tokens) m
        let price := fun q => linearWeight (linearIncrement composite T tm) q
        let priced := win.map (windowMakeRow price s.tokens)
        let rows := (windowSuffixes (windowOrder priced)).2
        let cap := (s.tokens.map price).prod * ((roundedPure composite T : ℚ) / scale)
        if !(decide (win.map Choice.value).Nodup) then none else
          let init : WindowAcc := ⟨s.budget,[],0,9*s.budget,2^s.exponent,cap⟩
          windowSweep (windowPrune s.need) windowTake (windowFinish s T (cutoff s)) rows init

end FleetCertificate



/- Structural facts for the finite row order and stored suffix prices.
   The proof does not rely on the order or the comparison heuristic. -/
open scoped BigOperators

namespace FleetCertificate

def WindowRow.tag (r : WindowRow) : Choice × ℚ := (r.choice,r.gain)

def windowSuffixBound : List WindowRow → ℚ
  | [] => 1
  | r :: _ => r.suffix

def windowSuffixValid : List WindowRow → Prop
  | [] => True
  | r :: rs => r.suffix = max 1 r.gain * windowSuffixBound rs ∧ windowSuffixValid rs

theorem windowInsert_perm (a : WindowRow) :
    ∀ rs, (windowInsert a rs).Perm (a :: rs) := by
  intro rs
  induction rs with
  | nil => exact List.Perm.refl _
  | cons b bs ih =>
    cases cmp : windowBefore a b with
    | true => simp [windowInsert,cmp]
    | false =>
      simpa only [windowInsert,cmp,Bool.false_eq_true,↓reduceIte] using
        (ih.cons b).trans (List.Perm.swap a b bs)

theorem windowOrder_perm (rs : List WindowRow) : (windowOrder rs).Perm rs := by
  induction rs with
  | nil => exact List.Perm.refl _
  | cons a as ih => exact (windowInsert_perm a (windowOrder as)).trans (ih.cons a)

theorem windowSuffixes_facts (rs : List WindowRow) :
    windowSuffixValid (windowSuffixes rs).2 ∧
      (windowSuffixes rs).1 = windowSuffixBound (windowSuffixes rs).2 ∧
      ((windowSuffixes rs).2.map WindowRow.tag) = rs.map WindowRow.tag := by
  induction rs with
  | nil => exact ⟨trivial,rfl,rfl⟩
  | cons a as ih =>
    obtain ⟨valid,stored,tags⟩ := ih
    simp only [windowSuffixes,windowSuffixValid,windowSuffixBound,List.map_cons]
    exact ⟨⟨by rw [stored],valid⟩,rfl,congrArg (List.cons a.tag) tags⟩

theorem windowSuffixBound_eq (rs : List WindowRow) (h : windowSuffixValid rs) :
    windowSuffixBound rs = (rs.map (fun r => max 1 r.gain)).prod := by
  induction rs with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨cost,tail⟩ := h
    change a.suffix = max 1 a.gain * (as.map (fun r => max 1 r.gain)).prod
    rw [cost,ih tail]

theorem windowPriced_tags (price : ℕ → ℚ) (ps : List ℕ) (cs : List Choice) :
    (((windowSuffixes (windowOrder (cs.map (windowMakeRow price ps)))).2).map WindowRow.tag).Perm
      ((cs.map (windowMakeRow price ps)).map WindowRow.tag) := by
  rw [(windowSuffixes_facts _).2.2]
  exact (windowOrder_perm _).map WindowRow.tag

end FleetCertificate



/- Requires WindowSweep and the general prime-token valuation. -/
open scoped BigOperators

namespace FleetCertificate

theorem windowTokenTake_member (ps : List ℕ) :
    ∀ d q, q ∈ windowTokenTake d ps → q ∈ ps := by
  induction ps with
  | nil => intro d q h; simp [windowTokenTake] at h
  | cons p ps ih =>
    intro d q h
    by_cases used : 1 < p ∧ d % p = 0
    · simp only [windowTokenTake,if_pos used,List.mem_cons] at h ⊢
      exact h.elim Or.inl (fun hq => Or.inr (ih _ _ hq))
    · simp only [windowTokenTake,if_neg used] at h
      exact List.mem_cons_of_mem _ (ih _ _ h)

theorem windowRemove_member (ps : List ℕ) :
    ∀ d q, q ∈ removeCost d ps → q ∈ ps := by
  induction ps with
  | nil => intro d q h; simp [removeCost] at h
  | cons p ps ih =>
    intro d q h
    by_cases used : 1 < p ∧ d % p = 0
    · simp only [removeCost,if_pos used] at h
      exact List.mem_cons_of_mem _ (ih _ _ h)
    · simp only [removeCost,if_neg used,List.mem_cons] at h ⊢
      exact h.elim Or.inl (fun hq => Or.inr (ih _ _ hq))

theorem windowTokenTake_prod (ps : List ℕ) (prime : ∀ q ∈ ps, q.Prime) :
    ∀ d, d ∣ ps.prod → (windowTokenTake d ps).prod = d := by
  induction ps with
  | nil =>
    intro d hd
    have de : d = 1 := Nat.dvd_one.mp (by simpa using hd)
    simp [windowTokenTake,de]
  | cons p ps ih =>
    intro d hd
    have pp := prime p List.mem_cons_self
    have rest : ∀ q ∈ ps, q.Prime := fun q hq => prime q (List.mem_cons_of_mem _ hq)
    change d ∣ p * ps.prod at hd
    by_cases pd : p ∣ d
    · obtain ⟨b, rfl⟩ := pd
      have bp : b ∣ ps.prod := Nat.dvd_of_mul_dvd_mul_left pp.pos hd
      have used : 1 < p ∧ (p * b) % p = 0 := ⟨pp.one_lt,Nat.mod_eq_zero_of_dvd ⟨b,rfl⟩⟩
      rw [windowTokenTake, if_pos used, List.prod_cons, Nat.mul_div_cancel_left b pp.pos,
        ih rest b bp]
    · have smaller : d ∣ ps.prod := (pp.coprime_iff_not_dvd.mpr pd).symm.dvd_of_dvd_mul_left hd
      have unused : ¬(1 < p ∧ d % p = 0) :=
        fun h => pd (Nat.dvd_of_mod_eq_zero h.2)
      rw [windowTokenTake,if_neg unused,ih rest d smaller]

theorem windowTokenTake_split (ps : List ℕ) :
    ∀ d, (windowTokenTake d ps).prod * (removeCost d ps).prod = ps.prod := by
  induction ps with
  | nil => intro d; simp [windowTokenTake,removeCost]
  | cons p ps ih =>
    intro d
    by_cases used : 1 < p ∧ d % p = 0
    · simp only [windowTokenTake,removeCost,if_pos used,List.prod_cons]
      rw [Nat.mul_assoc,ih]
    · simp only [windowTokenTake,removeCost,if_neg used,List.prod_cons]
      calc
        (windowTokenTake d ps).prod * (p * (removeCost d ps).prod) =
          p * ((windowTokenTake d ps).prod * (removeCost d ps).prod) := by ring
        _ = _ := by rw [ih]

theorem window_cost_price (ps : List ℕ) (prime : ∀ q ∈ ps, q.Prime)
    (price : ℕ → ℚ) (d : ℕ) (divides : d ∣ ps.prod) :
    ((windowTokenTake d ps).map price).prod = FleetSeparableTokenBound.primeWeight price d :=
  (FleetSeparableTokenBound.primeWeight_eq_of_prime_tokens price (windowTokenTake d ps) d
    (windowTokenTake_prod ps prime d divides)
    (fun q hq => prime q (windowTokenTake_member ps d q hq))).symm

end FleetCertificate



/- Requires WindowSweep and WindowRowFacts. This purely finite lemma follows
   the fixed subset selected by an arbitrary Boolean row predicate. -/

namespace FleetCertificate

def windowPickedProd {α : Type*} [Monoid α] (yes : WindowRow → Bool)
    (f : WindowRow → α) (rs : List WindowRow) : α := ((rs.filter yes).map f).prod

def windowPickedDyadic (yes : WindowRow → Bool) (rs : List WindowRow) : ℕ :=
  ((rs.filter yes).map (fun r => r.choice.dyadicExponent)).sum

def windowPickedValues (yes : WindowRow → Bool) (rs : List WindowRow) : List ℕ :=
  (rs.filter yes).map (fun r => r.choice.value)

theorem windowPickedGain_bound (yes : WindowRow → Bool) (rs : List WindowRow)
    (positive : ∀ r ∈ rs, 0 ≤ r.gain) :
    0 ≤ windowPickedProd yes WindowRow.gain rs ∧
      windowPickedProd yes WindowRow.gain rs ≤ (rs.map (fun r => max 1 r.gain)).prod := by
  induction rs with
  | nil => simp [windowPickedProd]
  | cons a as ih =>
    have nn := positive a List.mem_cons_self
    obtain ⟨tail,ub⟩ := ih (fun r hr => positive r (List.mem_cons_of_mem _ hr))
    cases hit : yes a with
    | false =>
      have bigger : windowPickedProd yes WindowRow.gain as ≤
          max 1 a.gain * (as.map (fun r => max 1 r.gain)).prod := by
        calc
          _ ≤ (as.map (fun r => max 1 r.gain)).prod := ub
          _ = 1 * (as.map (fun r => max 1 r.gain)).prod := by rw [one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (tail.trans ub)
      simpa [windowPickedProd,hit] using And.intro tail bigger
    | true =>
      have bigger := mul_le_mul (le_max_right (1:ℚ) a.gain) ub tail
        (zero_le_one.trans (le_max_left (1:ℚ) a.gain))
      simpa [windowPickedProd,hit] using And.intro (mul_nonneg nn tail) bigger

theorem windowPickedEuler (yes : WindowRow → Bool) (rs : List WindowRow) :
    windowPickedProd yes (fun r => r.choice.value) rs ≤
      windowPickedProd yes (fun r => r.choice.value+1) rs := by
  induction rs with
  | nil => simp [windowPickedProd]
  | cons a as ih =>
    cases hit : yes a with
    | false => simpa [windowPickedProd,hit] using ih
    | true =>
      simpa [windowPickedProd,hit] using Nat.mul_le_mul (Nat.le_succ a.choice.value) ih

/-- Each field states how the unprocessed choices would complete the actual
    subset. This avoids a separate invariant for the cardinality or the order
    of already-erased elements. -/
structure WindowPath (yes : WindowRow → Bool) (need : ℚ)
    (finalList : List ℕ) (finalDyadic finalRemaining : ℕ)
    (rs : List WindowRow) (acc : WindowAcc) : Prop where
  valid : windowSuffixValid rs
  gain_nonneg : ∀ r ∈ rs, 0 ≤ r.gain
  cost_pos : ∀ r ∈ rs, yes r = true → 0 < r.choice.oddPart
  cap_nonneg : 0 ≤ acc.cap
  price : need < acc.cap * windowPickedProd yes WindowRow.gain rs
  abundance : acc.abundanceDen * windowPickedProd yes (fun r => r.choice.value+1) rs <
    acc.abundanceNum * windowPickedProd yes (fun r => r.choice.value) rs
  remaining : acc.remaining = windowPickedProd yes (fun r => r.choice.oddPart) rs * finalRemaining
  dyadic : acc.dyadic + windowPickedDyadic yes rs = finalDyadic
  selected : (windowPickedValues yes rs).reverse ++ acc.selected = finalList

theorem WindowPath.keep {yes need finalList finalDyadic finalRemaining rs acc}
    (path : WindowPath yes need finalList finalDyadic finalRemaining rs acc) :
    windowPrune need rs acc = false := by
  have bound := (windowPickedGain_bound yes rs path.gain_nonneg).2
  rw [← windowSuffixBound_eq rs path.valid] at bound
  have strict := path.price.trans_le (mul_le_mul_of_nonneg_left bound path.cap_nonneg)
  cases rs with
  | nil => exact decide_eq_false (not_lt.mpr strict.le)
  | cons r rows => exact decide_eq_false (not_lt.mpr strict.le)

theorem WindowPath.next {yes need finalList finalDyadic finalRemaining r rs acc}
    (path : WindowPath yes need finalList finalDyadic finalRemaining (r::rs) acc) :
    WindowPath yes need finalList finalDyadic finalRemaining rs acc ∨
      ∃ next, windowTake r acc = some next ∧
        WindowPath yes need finalList finalDyadic finalRemaining rs next := by
  have valid := path.valid.2
  have nn := fun q (hq : q ∈ rs) => path.gain_nonneg q (List.mem_cons_of_mem _ hq)
  have cp := fun q (hq : q ∈ rs) => path.cost_pos q (List.mem_cons_of_mem _ hq)
  cases hit : yes r with
  | false =>
    left
    refine ⟨valid,nn,cp,path.cap_nonneg,?_,?_,?_,?_,?_⟩
    · simpa [windowPickedProd,hit] using path.price
    · simpa [windowPickedProd,hit] using path.abundance
    · simpa [windowPickedProd,hit] using path.remaining
    · simpa [windowPickedDyadic,hit] using path.dyadic
    · simpa [windowPickedValues,hit] using path.selected
  | true =>
    right
    let d := r.choice.oddPart
    let n := r.choice.value
    let tailD := windowPickedProd yes (fun q => q.choice.oddPart) rs
    let tailR := windowPickedProd yes (fun q => q.choice.value) rs
    let tailS := windowPickedProd yes (fun q => q.choice.value+1) rs
    have dp : 0 < d := path.cost_pos r List.mem_cons_self hit
    have rem : acc.remaining = d * (tailD * finalRemaining) := by
      simpa [d,tailD,windowPickedProd,hit,mul_assoc] using path.remaining
    have afford : acc.remaining % d = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨tailD * finalRemaining,rem⟩
    have final_abundance : (acc.abundanceDen * (n+1)) * tailS <
        (acc.abundanceNum * n) * tailR := by
      simpa [windowPickedProd,hit,n,tailR,tailS,mul_assoc] using path.abundance
    have denominator_bound : tailR ≤ tailS := windowPickedEuler yes rs
    have single : acc.abundanceDen * (n+1) < acc.abundanceNum * n :=
      Nat.lt_of_mul_lt_mul_right
        ((Nat.mul_le_mul_left _ denominator_bound).trans_lt final_abundance)
    let next : WindowAcc := ⟨acc.remaining/d,n::acc.selected,
      acc.dyadic+r.choice.dyadicExponent,acc.abundanceNum*n,acc.abundanceDen*(n+1),acc.cap*r.gain⟩
    have stepping : windowTake r acc = some next := by
      change (if acc.remaining % d = 0 ∧ acc.abundanceDen*(n+1) < acc.abundanceNum*n
        then some next else none) = some next
      rw [if_pos ⟨afford,single⟩]
    refine ⟨next,stepping,valid,nn,cp,mul_nonneg path.cap_nonneg
      (path.gain_nonneg r List.mem_cons_self),?_,final_abundance,?_,?_,?_⟩
    · simpa [next,windowPickedProd,hit,mul_assoc] using path.price
    · change acc.remaining / d = tailD * finalRemaining
      rw [rem,Nat.mul_div_cancel_left _ dp]
    · simpa [next,windowPickedDyadic,hit,add_assoc] using path.dyadic
    · simpa [next,windowPickedValues,hit,List.append_assoc,n] using path.selected

theorem windowSweep_follows {β : Type*} (yes : WindowRow → Bool) (need : ℚ)
    (finalList : List ℕ) (finalDyadic finalRemaining : ℕ)
    (finish : WindowAcc → Option (List β)) (goal : β → Prop)
    (emit : ∀ acc bs, acc.selected = finalList → acc.dyadic = finalDyadic →
      acc.remaining = finalRemaining → finish acc = some bs → ∃ b ∈ bs, goal b)
    (rs : List WindowRow) (acc : WindowAcc) (bs : List β)
    (initial : WindowPath yes need finalList finalDyadic finalRemaining rs acc)
    (accepted : windowSweep (windowPrune need) windowTake finish rs acc = some bs) :
    ∃ b ∈ bs, goal b := by
  apply windowSweep_complete (windowPrune need) windowTake finish
    (WindowPath yes need finalList finalDyadic finalRemaining) goal
    (fun _ _ h => h.keep) (fun _ _ _ h => h.next) _ rs acc bs initial accepted
  intro a outputs path done
  apply emit a outputs
  · simpa [windowPickedValues] using path.selected
  · simpa [windowPickedDyadic] using path.dyadic
  · simpa [windowPickedProd] using path.remaining
  · exact done

end FleetCertificate


#print axioms FleetCertificate.windowOrder_perm
#print axioms FleetCertificate.windowSuffixes_facts
#print axioms FleetCertificate.windowPriced_tags
#print axioms FleetCertificate.windowTokenTake_prod
#print axioms FleetCertificate.windowTokenTake_split
#print axioms FleetCertificate.window_cost_price
#print axioms FleetCertificate.WindowPath.keep
#print axioms FleetCertificate.WindowPath.next
#print axioms FleetCertificate.windowSweep_follows



namespace FleetCertificate

/-- Zero certifies an ordinary terminal cap. T+1 executes the certified
    whole-window step with upper endpoint T. There are no unchecked jumps
    or externally supplied child states. -/
def windowPlan {α : Type*} (leaf : α → Bool)
    (children : α → ℕ → Option (List α)) : List ℕ → List α → Bool
  | [], todo => todo.isEmpty
  | _ :: _, [] => false
  | 0 :: code, s :: todo => if leaf s then windowPlan leaf children code todo else false
  | (T+1) :: code, s :: todo =>
    match children s T with
    | none => false
    | some kids => windowPlan leaf children code (kids ++ todo)

theorem windowPlan_sound {α : Type*} (Bad : α → Prop) (leaf : α → Bool)
    (children : α → ℕ → Option (List α)) (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, children s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ∀ code todo, windowPlan leaf children code todo = true → ∀ s ∈ todo, ¬ Bad s := by
  intro code
  induction code with
  | nil =>
    intro todo accepted s hs
    cases todo with
    | nil => simp at hs
    | cons a as => simp [windowPlan] at accepted
  | cons op code ih =>
    intro todo accepted s hs
    cases todo with
    | nil => simp at hs
    | cons head tail =>
      cases op with
      | zero =>
        cases live : leaf head with
        | false => simp [windowPlan,live] at accepted
        | true =>
          have next : windowPlan leaf children code tail = true := by
            simpa [windowPlan,live] using accepted
          rcases List.mem_cons.mp hs with rfl | rest
          · exact leaf_sound _ live
          · exact ih tail next s rest
      | succ T =>
        cases child : children head T with
        | none => simp [windowPlan,child] at accepted
        | some kids =>
          have next : windowPlan leaf children code (kids ++ tail) = true := by
            simpa [windowPlan,child] using accepted
          rcases List.mem_cons.mp hs with rfl | rest
          · intro bad
            obtain ⟨x,member,still⟩ := step_sound _ T kids child bad
            exact ih (kids++tail) next x (List.mem_append.mpr (Or.inl member)) still
          · exact ih (kids++tail) next s (List.mem_append.mpr (Or.inr rest))

end FleetCertificate

namespace FleetCertificate.WindowProgramNo281

open W20CompositeOracle

private abbrev leaf := leafOKLinearDirect isComposite

private abbrev next := windowChildren isComposite

private theorem closed_cons {Bad : State → Prop} {s : State} {ss : List State}
    (head : ¬ Bad s) (tail : ∀ q ∈ ss, ¬ Bad q) : ∀ q ∈ s :: ss, ¬ Bad q := by
  intro q h
  rcases List.mem_cons.mp h with rfl | rest
  · exact head
  · exact tail q rest

private theorem closed_nil {Bad : State → Prop} : ∀ q ∈ ([] : List State), ¬ Bad q := by simp

private def s1 : State := ⟨[557, 761, 3, 47],29,1723⟩

private def s2 : State := ⟨[761, 991, 3, 3, 3, 47],33,1723⟩

private def s3 : State := ⟨[1151, 761, 991, 3, 47],40,1723⟩

private def s4 : State := ⟨[761, 743, 3, 3, 47],31,1723⟩

private def s5 : State := ⟨[1151, 761, 743, 47],38,1723⟩

private def s6 : State := ⟨[751, 3, 3, 3, 3, 31, 127],31,1723⟩

private def s7 : State := ⟨[1151, 751, 3, 3, 31, 127],38,1723⟩

private def s8 : State := ⟨[557, 751, 3, 3, 127],32,1723⟩

private def s9 : State := ⟨[1151, 557, 751, 127],39,1723⟩

private def s10 : State := ⟨[1523, 557, 751, 3],34,1723⟩

private def s11 : State := ⟨[761, 751, 3, 3, 3, 31],32,1723⟩

private def s12 : State := ⟨[1151, 761, 751, 3, 31],39,1723⟩

private def s13 : State := ⟨[557, 761, 751, 3],33,1723⟩

private def s16 : State := ⟨[761, 1487, 751, 3, 3],36,1723⟩

private def s17 : State := ⟨[1151, 761, 1487, 751],43,1723⟩

private def s18 : State := ⟨[761, 863, 751, 31],37,1723⟩

private def s19 : State := ⟨[991, 751, 3, 3, 3, 3, 127],36,1723⟩

private def s20 : State := ⟨[1151, 991, 751, 3, 3, 127],43,1723⟩

private def s21 : State := ⟨[1523, 991, 751, 3, 3, 3],38,1723⟩

private def s22 : State := ⟨[1151, 1523, 991, 751, 3],45,1723⟩

private def s24 : State := ⟨[761, 991, 751, 3, 3, 3],37,1723⟩

private def s25 : State := ⟨[1151, 761, 991, 751, 3],44,1723⟩

private def s108 : State := ⟨[863, 991, 751, 3, 127],41,1723⟩

private def s109 : State := ⟨[1523, 863, 991, 751],43,1723⟩

private def s110 : State := ⟨[761, 863, 991, 751],42,1723⟩

private def s122 : State := ⟨[647, 991, 751, 127],39,1723⟩

private def s123 : State := ⟨[743, 751, 3, 3, 3, 127],34,1723⟩

private def s124 : State := ⟨[1151, 743, 751, 3, 127],41,1723⟩

private def s125 : State := ⟨[1523, 743, 751, 3, 3],36,1723⟩

private def s126 : State := ⟨[1151, 1523, 743, 751],43,1723⟩

private def s143 : State := ⟨[761, 743, 751, 3, 3],35,1723⟩

private def s149 : State := ⟨[1151, 761, 743, 751],42,1723⟩

private def s151 : State := ⟨[863, 743, 751, 127],39,1723⟩

private def s152 : State := ⟨[563, 3, 3, 3, 31, 127],29,1723⟩

private def s153 : State := ⟨[1151, 563, 3, 31, 127],36,1723⟩

private def s154 : State := ⟨[1523, 563, 3, 3, 31],31,1723⟩

private def s155 : State := ⟨[1151, 1523, 563, 31],38,1723⟩

private def s156 : State := ⟨[557, 563, 3, 127],30,1723⟩

private def s157 : State := ⟨[1523, 557, 563],32,1723⟩

private def s161 : State := ⟨[761, 563, 3, 3, 31],30,1723⟩

private def s162 : State := ⟨[1151, 761, 563, 31],37,1723⟩

private def s199 : State := ⟨[557, 761, 563],31,1723⟩

private def s211 : State := ⟨[1487, 563, 3, 3, 127],33,1723⟩

private def s212 : State := ⟨[1151, 1487, 563, 127],40,1723⟩

private def s213 : State := ⟨[761, 1487, 563, 3],34,1723⟩

private def s214 : State := ⟨[863, 563, 31, 127],34,1723⟩

private def s215 : State := ⟨[991, 563, 3, 3, 3, 127],34,1723⟩

private def s216 : State := ⟨[1151, 991, 563, 3, 127],41,1723⟩

private def s219 : State := ⟨[1523, 991, 563, 3, 3],36,1723⟩

private def s220 : State := ⟨[1151, 1523, 991, 563],43,1723⟩

private def s230 : State := ⟨[6143, 2251, 761, 991, 3],48,15137⟩

private def s231 : State := ⟨[7927, 6143, 2251, 761, 3],51,15137⟩

private def s232 : State := ⟨[8191, 2251, 761, 991, 3, 3],50,15137⟩

private def s233 : State := ⟨[7927, 8191, 2251, 761, 3, 3],53,15137⟩

private def s234 : State := ⟨[7927, 13697, 8191, 2251],54,15137⟩

private def s235 : State := ⟨[6143, 8191, 2251, 761, 991, 3],61,15137⟩

private def s239 : State := ⟨[131071, 36857, 7927, 8191, 2251, 761],82,144061⟩

private def s240 : State := ⟨[72031, 36857, 7927, 8191, 761],70,144061⟩

private def s241 : State := ⟨[131071, 72031, 36857, 7927, 8191, 761],87,144061⟩

private def s242 : State := ⟨[131071, 36527, 7927, 6143, 8191, 2251],85,144061⟩

private def s243 : State := ⟨[72031, 36527, 7927, 6143, 8191],73,144061⟩

private def s244 : State := ⟨[131071, 72031, 36527, 7927, 6143, 8191],90,144061⟩

private def s245 : State := ⟨[27011, 7927, 6143, 8191, 761],66,144061⟩

private def s246 : State := ⟨[131071, 27011, 7927, 6143, 8191, 761],83,144061⟩

private def s247 : State := ⟨[24571, 7927, 8191, 2251, 761, 3],66,144061⟩

private def s248 : State := ⟨[131071, 24571, 7927, 8191, 2251, 761, 3],83,144061⟩

private def s249 : State := ⟨[72031, 24571, 7927, 8191, 761, 3],71,144061⟩

private def s305 : State := ⟨[131071, 72031, 24571, 7927, 8191, 761, 3],88,144061⟩

private def s403 : State := ⟨[36527, 24571, 7927, 8191, 2251],70,144061⟩

private def s405 : State := ⟨[16381, 7927, 6143, 2251, 761, 3],65,144061⟩

private def s409 : State := ⟨[131071, 16381, 7927, 6143, 2251, 761, 3],82,144061⟩

private def s238 : State := ⟨[7927, 6143, 8191, 2251, 761, 3],64,15137⟩

private def s229 : State := ⟨[761, 991, 563, 3, 3],35,1723⟩

private def s422 : State := ⟨[1151, 761, 991, 563],42,1723⟩

private def s423 : State := ⟨[863, 991, 563, 127],39,1723⟩

private def s424 : State := ⟨[743, 563, 3, 3, 127],32,1723⟩

private def s425 : State := ⟨[1151, 743, 563, 127],39,1723⟩

private def s447 : State := ⟨[1523, 743, 563, 3],34,1723⟩

private def s522 : State := ⟨[11887, 9007, 6143, 761],52,16381⟩

private def s523 : State := ⟨[11887, 9007, 8191, 761, 3],54,16381⟩

private def s524 : State := ⟨[6143, 8191, 761, 743, 563],57,16381⟩

private def s525 : State := ⟨[11887, 6143, 8191, 761, 563],61,16381⟩

private def s526 : State := ⟨[9007, 6143, 8191, 761, 743],61,16381⟩

private def s527 : State := ⟨[11887, 9007, 6143, 8191, 761],65,16381⟩

private def s601 : State := ⟨[4457, 8191, 761, 563],47,16381⟩

private def s602 : State := ⟨[9007, 4457, 8191, 761],51,16381⟩

private def s617 : State := ⟨[2971, 761, 563, 3],35,16381⟩

private def s618 : State := ⟨[9007, 2971, 761, 3],39,16381⟩

private def s625 : State := ⟨[6143, 2971, 761, 563],46,16381⟩

private def s627 : State := ⟨[8191, 2971, 761, 563, 3],48,16381⟩

private def s642 : State := ⟨[9007, 8191, 2971, 761, 3],52,16381⟩

private def s762 : State := ⟨[2251, 761, 743, 3],35,16381⟩

private def s763 : State := ⟨[11887, 2251, 761, 3],39,16381⟩

private def s778 : State := ⟨[8191, 2251, 761, 743, 3],48,16381⟩

private def s521 : State := ⟨[761, 743, 563, 3],33,1723⟩

private def s881 : State := ⟨[431, 3, 31, 47, 127],31,1723⟩

private def s882 : State := ⟨[1523, 431, 31, 47],33,1723⟩

private def s883 : State := ⟨[761, 431, 31, 47],32,1723⟩

private def s885 : State := ⟨[1487, 431, 47, 127],35,1723⟩

private def s886 : State := ⟨[991, 431, 3, 47, 127],36,1723⟩

private def s887 : State := ⟨[1523, 991, 431, 47],38,1723⟩

private def s890 : State := ⟨[761, 991, 431, 47],37,1723⟩

private def s893 : State := ⟨[743, 431, 47, 127],34,1723⟩

private def s895 : State := ⟨[751, 431, 3, 31, 127],35,1723⟩

private def s944 : State := ⟨[6007, 6091, 431, 31],42,7933⟩

private def s945 : State := ⟨[3967, 1523, 751, 431],44,7933⟩

private def s946 : State := ⟨[6007, 3967, 1523, 431],47,7933⟩

private def s964 : State := ⟨[6091, 3967, 751, 431],46,7933⟩

private def s1052 : State := ⟨[6007, 6091, 3967, 431],49,7933⟩

private def s1078 : State := ⟨[1723, 1523, 751, 31],39,7933⟩

private def s943 : State := ⟨[1523, 751, 431, 31],37,1723⟩

private def s1163 : State := ⟨[761, 751, 431, 31],36,1723⟩

private def s1174 : State := ⟨[1487, 751, 431, 127],39,1723⟩

private def s1176 : State := ⟨[7927, 751, 431, 3, 127],43,16381⟩

private def s1177 : State := ⟨[9011, 7927, 431, 127],45,16381⟩

private def s1178 : State := ⟨[10343, 7927, 751, 127],46,16381⟩

private def s1179 : State := ⟨[5171, 991, 751, 127],42,16381⟩

private def s1180 : State := ⟨[7927, 5171, 751, 127],45,16381⟩

private def s1181 : State := ⟨[6007, 991, 431, 3, 127],43,16381⟩

private def s1182 : State := ⟨[10343, 6007, 991, 127],46,16381⟩

private def s1183 : State := ⟨[7927, 6007, 431, 3, 127],46,16381⟩

private def s1190 : State := ⟨[5171, 6007, 991, 127],45,16381⟩

private def s1194 : State := ⟨[6143, 991, 751, 431, 127],51,16381⟩

private def s1195 : State := ⟨[7927, 6143, 751, 431, 127],54,16381⟩

private def s1196 : State := ⟨[6007, 6143, 991, 431, 127],54,16381⟩

private def s1197 : State := ⟨[8191, 991, 751, 431, 3, 127],53,16381⟩

private def s1198 : State := ⟨[9011, 8191, 991, 431, 127],55,16381⟩

private def s1199 : State := ⟨[10343, 8191, 991, 751, 127],56,16381⟩

private def s1200 : State := ⟨[7927, 8191, 751, 431, 3, 127],56,16381⟩

private def s1238 : State := ⟨[9011, 7927, 8191, 431, 127],58,16381⟩

private def s1256 : State := ⟨[10343, 7927, 8191, 751, 127],59,16381⟩

private def s1266 : State := ⟨[5171, 8191, 991, 751, 127],55,16381⟩

private def s1267 : State := ⟨[6007, 8191, 991, 431, 3, 127],56,16381⟩

private def s1343 : State := ⟨[6143, 8191, 991, 751, 431, 127],64,16381⟩

private def s1175 : State := ⟨[991, 751, 431, 3, 127],40,1723⟩

private def s1376 : State := ⟨[743, 751, 431, 127],38,1723⟩

private def s1377 : State := ⟨[563, 431, 31, 127],33,1723⟩

private def s0 : State := ⟨[3, 3, 3, 3, 31, 47, 127],27,414⟩

private def p1 : List ℕ := [6274]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1 : windowPlan leaf next p1 [s1] = true := by decide +kernel

#print axioms accepted1

private theorem block1 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1 := windowPlan_sound Bad leaf next leaf_sound step_sound p1 [s1] accepted1 s1 List.mem_cons_self

private def p2 : List ℕ := [1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted2 : windowPlan leaf next p2 [s2] = true := by decide +kernel

#print axioms accepted2

private theorem block2 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s2 := windowPlan_sound Bad leaf next leaf_sound step_sound p2 [s2] accepted2 s2 List.mem_cons_self

private def p3 : List ℕ := [7652]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted3 : windowPlan leaf next p3 [s3] = true := by decide +kernel

#print axioms accepted3

private theorem block3 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s3 := windowPlan_sound Bad leaf next leaf_sound step_sound p3 [s3] accepted3 s3 List.mem_cons_self

private def p4 : List ℕ := [5932]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted4 : windowPlan leaf next p4 [s4] = true := by decide +kernel

#print axioms accepted4

private theorem block4 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s4 := windowPlan_sound Bad leaf next leaf_sound step_sound p4 [s4] accepted4 s4 List.mem_cons_self

private def p5 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted5 : windowPlan leaf next p5 [s5] = true := by decide +kernel

#print axioms accepted5

private theorem block5 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s5 := windowPlan_sound Bad leaf next leaf_sound step_sound p5 [s5] accepted5 s5 List.mem_cons_self

private def p6 : List ℕ := [4887]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted6 : windowPlan leaf next p6 [s6] = true := by decide +kernel

#print axioms accepted6

private theorem block6 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s6 := windowPlan_sound Bad leaf next leaf_sound step_sound p6 [s6] accepted6 s6 List.mem_cons_self

private def p7 : List ℕ := [5678]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted7 : windowPlan leaf next p7 [s7] = true := by decide +kernel

#print axioms accepted7

private theorem block7 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s7 := windowPlan_sound Bad leaf next leaf_sound step_sound p7 [s7] accepted7 s7 List.mem_cons_self

private def p8 : List ℕ := [7387]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted8 : windowPlan leaf next p8 [s8] = true := by decide +kernel

#print axioms accepted8

private theorem block8 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s8 := windowPlan_sound Bad leaf next leaf_sound step_sound p8 [s8] accepted8 s8 List.mem_cons_self

private def p9 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted9 : windowPlan leaf next p9 [s9] = true := by decide +kernel

#print axioms accepted9

private theorem block9 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s9 := windowPlan_sound Bad leaf next leaf_sound step_sound p9 [s9] accepted9 s9 List.mem_cons_self

private def p10 : List ℕ := [9677]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted10 : windowPlan leaf next p10 [s10] = true := by decide +kernel

#print axioms accepted10

private theorem block10 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s10 := windowPlan_sound Bad leaf next leaf_sound step_sound p10 [s10] accepted10 s10 List.mem_cons_self

private def p11 : List ℕ := [6738]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted11 : windowPlan leaf next p11 [s11] = true := by decide +kernel

#print axioms accepted11

private theorem block11 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s11 := windowPlan_sound Bad leaf next leaf_sound step_sound p11 [s11] accepted11 s11 List.mem_cons_self

private def p12 : List ℕ := [7934]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted12 : windowPlan leaf next p12 [s12] = true := by decide +kernel

#print axioms accepted12

private theorem block12 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s12 := windowPlan_sound Bad leaf next leaf_sound step_sound p12 [s12] accepted12 s12 List.mem_cons_self

private def p13 : List ℕ := [16382,0,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted13 : windowPlan leaf next p13 [s13] = true := by decide +kernel

#print axioms accepted13

private theorem block13 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s13 := windowPlan_sound Bad leaf next leaf_sound step_sound p13 [s13] accepted13 s13 List.mem_cons_self

private def p16 : List ℕ := [8217]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted16 : windowPlan leaf next p16 [s16] = true := by decide +kernel

#print axioms accepted16

private theorem block16 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s16 := windowPlan_sound Bad leaf next leaf_sound step_sound p16 [s16] accepted16 s16 List.mem_cons_self

private def p17 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted17 : windowPlan leaf next p17 [s17] = true := by decide +kernel

#print axioms accepted17

private theorem block17 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s17 := windowPlan_sound Bad leaf next leaf_sound step_sound p17 [s17] accepted17 s17 List.mem_cons_self

private def p18 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted18 : windowPlan leaf next p18 [s18] = true := by decide +kernel

#print axioms accepted18

private theorem block18 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s18 := windowPlan_sound Bad leaf next leaf_sound step_sound p18 [s18] accepted18 s18 List.mem_cons_self

private def p19 : List ℕ := [6721]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted19 : windowPlan leaf next p19 [s19] = true := by decide +kernel

#print axioms accepted19

private theorem block19 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s19 := windowPlan_sound Bad leaf next leaf_sound step_sound p19 [s19] accepted19 s19 List.mem_cons_self

private def p20 : List ℕ := [8829]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted20 : windowPlan leaf next p20 [s20] = true := by decide +kernel

#print axioms accepted20

private theorem block20 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s20 := windowPlan_sound Bad leaf next leaf_sound step_sound p20 [s20] accepted20 s20 List.mem_cons_self

private def p21 : List ℕ := [7906]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted21 : windowPlan leaf next p21 [s21] = true := by decide +kernel

#print axioms accepted21

private theorem block21 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s21 := windowPlan_sound Bad leaf next leaf_sound step_sound p21 [s21] accepted21 s21 List.mem_cons_self

private def p22 : List ℕ := [12102,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted22 : windowPlan leaf next p22 [s22] = true := by decide +kernel

#print axioms accepted22

private theorem block22 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s22 := windowPlan_sound Bad leaf next leaf_sound step_sound p22 [s22] accepted22 s22 List.mem_cons_self

private def p24 : List ℕ := [11694]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted24 : windowPlan leaf next p24 [s24] = true := by decide +kernel

#print axioms accepted24

private theorem block24 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s24 := windowPlan_sound Bad leaf next leaf_sound step_sound p24 [s24] accepted24 s24 List.mem_cons_self

private def p25 : List ℕ := [16382,67228,0,0,307710,1048574,5529248,9865089,0,42249,0,63337,0,75361,185636,636191,0,1027371,0,0,178026,322824,1048574,1048574,8547561,5725299,9614773,257152974,14558925,0,63676401,251951420,0,2096894,14550832,24182905,33554168,119859529,167561925,24016490,92222554,33554168,249698169,1491162528,401499210,2584971073,6382945334,99282020351,51063562664,1,1099376361464,8795010891704,49262865401931,2618603388,16267386051,11788685035,6382945334,40035580233,75262051505,74499480482,185296514623,162206863066,1747711616,49365,0,88895,0,119473,0,99038,276683,451641,0,1048574,6873072,38064597,33554168,0,145951922,797538465,1132582123,2201747364,19669707598]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted25 : windowPlan leaf next p25 [s25] = true := by decide +kernel

#print axioms accepted25

private theorem block25 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s25 := windowPlan_sound Bad leaf next leaf_sound step_sound p25 [s25] accepted25 s25 List.mem_cons_self

private def p108 : List ℕ := [9192]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted108 : windowPlan leaf next p108 [s108] = true := by decide +kernel

#print axioms accepted108

private theorem block108 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s108 := windowPlan_sound Bad leaf next leaf_sound step_sound p108 [s108] accepted108 s108 List.mem_cons_self

private def p109 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted109 : windowPlan leaf next p109 [s109] = true := by decide +kernel

#print axioms accepted109

private theorem block109 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s109 := windowPlan_sound Bad leaf next leaf_sound step_sound p109 [s109] accepted109 s109 List.mem_cons_self

private def p110 : List ℕ := [16382,947779,5120822,524222,1048574,5333751,12268677,65441455,98435054,536866808,3072514576,3356771287]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted110 : windowPlan leaf next p110 [s110] = true := by decide +kernel

#print axioms accepted110

private theorem block110 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s110 := windowPlan_sound Bad leaf next leaf_sound step_sound p110 [s110] accepted110 s110 List.mem_cons_self

private def p122 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted122 : windowPlan leaf next p122 [s122] = true := by decide +kernel

#print axioms accepted122

private theorem block122 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s122 := windowPlan_sound Bad leaf next leaf_sound step_sound p122 [s122] accepted122 s122 List.mem_cons_self

private def p123 : List ℕ := [6829]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted123 : windowPlan leaf next p123 [s123] = true := by decide +kernel

#print axioms accepted123

private theorem block123 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s123 := windowPlan_sound Bad leaf next leaf_sound step_sound p123 [s123] accepted123 s123 List.mem_cons_self

private def p124 : List ℕ := [9483]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted124 : windowPlan leaf next p124 [s124] = true := by decide +kernel

#print axioms accepted124

private theorem block124 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s124 := windowPlan_sound Bad leaf next leaf_sound step_sound p124 [s124] accepted124 s124 List.mem_cons_self

private def p125 : List ℕ := [8294]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted125 : windowPlan leaf next p125 [s125] = true := by decide +kernel

#print axioms accepted125

private theorem block125 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s125 := windowPlan_sound Bad leaf next leaf_sound step_sound p125 [s125] accepted125 s125 List.mem_cons_self

private def p126 : List ℕ := [14619,208268,1048574,9737862,1,436943,1048574,1048574,9272570,15887337,389410808,778821614,100389318,10430189,156958003,47534,47534]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted126 : windowPlan leaf next p126 [s126] = true := by decide +kernel

#print axioms accepted126

private theorem block126 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s126 := windowPlan_sound Bad leaf next leaf_sound step_sound p126 [s126] accepted126 s126 List.mem_cons_self

private def p143 : List ℕ := [13563,39242,38891,47534,158061,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted143 : windowPlan leaf next p143 [s143] = true := by decide +kernel

#print axioms accepted143

private theorem block143 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s143 := windowPlan_sound Bad leaf next leaf_sound step_sound p143 [s143] accepted143 s143 List.mem_cons_self

private def p149 : List ℕ := [16382,330360]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted149 : windowPlan leaf next p149 [s149] = true := by decide +kernel

#print axioms accepted149

private theorem block149 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s149 := windowPlan_sound Bad leaf next leaf_sound step_sound p149 [s149] accepted149 s149 List.mem_cons_self

private def p151 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted151 : windowPlan leaf next p151 [s151] = true := by decide +kernel

#print axioms accepted151

private theorem block151 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s151 := windowPlan_sound Bad leaf next leaf_sound step_sound p151 [s151] accepted151 s151 List.mem_cons_self

private def p152 : List ℕ := [4937]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted152 : windowPlan leaf next p152 [s152] = true := by decide +kernel

#print axioms accepted152

private theorem block152 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s152 := windowPlan_sound Bad leaf next leaf_sound step_sound p152 [s152] accepted152 s152 List.mem_cons_self

private def p153 : List ℕ := [5894]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted153 : windowPlan leaf next p153 [s153] = true := by decide +kernel

#print axioms accepted153

private theorem block153 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s153 := windowPlan_sound Bad leaf next leaf_sound step_sound p153 [s153] accepted153 s153 List.mem_cons_self

private def p154 : List ℕ := [5412]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted154 : windowPlan leaf next p154 [s154] = true := by decide +kernel

#print axioms accepted154

private theorem block154 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s154 := windowPlan_sound Bad leaf next leaf_sound step_sound p154 [s154] accepted154 s154 List.mem_cons_self

private def p155 : List ℕ := [6975]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted155 : windowPlan leaf next p155 [s155] = true := by decide +kernel

#print axioms accepted155

private theorem block155 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s155 := windowPlan_sound Bad leaf next leaf_sound step_sound p155 [s155] accepted155 s155 List.mem_cons_self

private def p156 : List ℕ := [8264]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted156 : windowPlan leaf next p156 [s156] = true := by decide +kernel

#print axioms accepted156

private theorem block156 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s156 := windowPlan_sound Bad leaf next leaf_sound step_sound p156 [s156] accepted156 s156 List.mem_cons_self

private def p157 : List ℕ := [12553,144062,1048574,18251774]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted157 : windowPlan leaf next p157 [s157] = true := by decide +kernel

#print axioms accepted157

private theorem block157 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s157 := windowPlan_sound Bad leaf next leaf_sound step_sound p157 [s157] accepted157 s157 List.mem_cons_self

private def p161 : List ℕ := [7248]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted161 : windowPlan leaf next p161 [s161] = true := by decide +kernel

#print axioms accepted161

private theorem block161 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s161 := windowPlan_sound Bad leaf next leaf_sound step_sound p161 [s161] accepted161 s161 List.mem_cons_self

private def p162 : List ℕ := [7934,16382,16382,16382,115545,16382,144062,1048574,21860210,988233,4249978,1048574,6139222,9868107,144062,524222,1048574,10380259,167769338,524222,1048574,26431071,2096894,41153648,524222,1048574,6519303,16248824,146721490,11735968460,2096894,15241976,27197697,143640302,166767261,820600962,26401080]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted162 : windowPlan leaf next p162 [s162] = true := by decide +kernel

#print axioms accepted162

private theorem block162 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s162 := windowPlan_sound Bad leaf next leaf_sound step_sound p162 [s162] accepted162 s162 List.mem_cons_self

private def p199 : List ℕ := [16382,342621,524222,1048574,1048574,5577628,1048574,5529481,10137319,25618994,181743534,407847775]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted199 : windowPlan leaf next p199 [s199] = true := by decide +kernel

#print axioms accepted199

private theorem block199 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s199 := windowPlan_sound Bad leaf next leaf_sound step_sound p199 [s199] accepted199 s199 List.mem_cons_self

private def p211 : List ℕ := [5446]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted211 : windowPlan leaf next p211 [s211] = true := by decide +kernel

#print axioms accepted211

private theorem block211 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s211 := windowPlan_sound Bad leaf next leaf_sound step_sound p211 [s211] accepted211 s211 List.mem_cons_self

private def p212 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted212 : windowPlan leaf next p212 [s212] = true := by decide +kernel

#print axioms accepted212

private theorem block212 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s212 := windowPlan_sound Bad leaf next leaf_sound step_sound p212 [s212] accepted212 s212 List.mem_cons_self

private def p213 : List ℕ := [9519]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted213 : windowPlan leaf next p213 [s213] = true := by decide +kernel

#print axioms accepted213

private theorem block213 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s213 := windowPlan_sound Bad leaf next leaf_sound step_sound p213 [s213] accepted213 s213 List.mem_cons_self

private def p214 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted214 : windowPlan leaf next p214 [s214] = true := by decide +kernel

#print axioms accepted214

private theorem block214 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s214 := windowPlan_sound Bad leaf next leaf_sound step_sound p214 [s214] accepted214 s214 List.mem_cons_self

private def p215 : List ℕ := [7157]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted215 : windowPlan leaf next p215 [s215] = true := by decide +kernel

#print axioms accepted215

private theorem block215 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s215 := windowPlan_sound Bad leaf next leaf_sound step_sound p215 [s215] accepted215 s215 List.mem_cons_self

private def p216 : List ℕ := [10227,0,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted216 : windowPlan leaf next p216 [s216] = true := by decide +kernel

#print axioms accepted216

private theorem block216 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s216 := windowPlan_sound Bad leaf next leaf_sound step_sound p216 [s216] accepted216 s216 List.mem_cons_self

private def p219 : List ℕ := [8857]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted219 : windowPlan leaf next p219 [s219] = true := by decide +kernel

#print axioms accepted219

private theorem block219 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s219 := windowPlan_sound Bad leaf next leaf_sound step_sound p219 [s219] accepted219 s219 List.mem_cons_self

private def p220 : List ℕ := [16382,166423,101996,141064,144062,524222,1048574,9076890,25746610]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted220 : windowPlan leaf next p220 [s220] = true := by decide +kernel

#print axioms accepted220

private theorem block220 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s220 := windowPlan_sound Bad leaf next leaf_sound step_sound p220 [s220] accepted220 s220 List.mem_cons_self

private def p230 : List ℕ := [43974]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted230 : windowPlan leaf next p230 [s230] = true := by decide +kernel

#print axioms accepted230

private theorem block230 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s230 := windowPlan_sound Bad leaf next leaf_sound step_sound p230 [s230] accepted230 s230 List.mem_cons_self

private def p231 : List ℕ := [72815]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted231 : windowPlan leaf next p231 [s231] = true := by decide +kernel

#print axioms accepted231

private theorem block231 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s231 := windowPlan_sound Bad leaf next leaf_sound step_sound p231 [s231] accepted231 s231 List.mem_cons_self

private def p232 : List ℕ := [44562]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted232 : windowPlan leaf next p232 [s232] = true := by decide +kernel

#print axioms accepted232

private theorem block232 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s232 := windowPlan_sound Bad leaf next leaf_sound step_sound p232 [s232] accepted232 s232 List.mem_cons_self

private def p233 : List ℕ := [68683]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted233 : windowPlan leaf next p233 [s233] = true := by decide +kernel

#print axioms accepted233

private theorem block233 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s233 := windowPlan_sound Bad leaf next leaf_sound step_sound p233 [s233] accepted233 s233 List.mem_cons_self

private def p234 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted234 : windowPlan leaf next p234 [s234] = true := by decide +kernel

#print axioms accepted234

private theorem block234 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s234 := windowPlan_sound Bad leaf next leaf_sound step_sound p234 [s234] accepted234 s234 List.mem_cons_self

private def p235 : List ℕ := [81494,0,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted235 : windowPlan leaf next p235 [s235] = true := by decide +kernel

#print axioms accepted235

private theorem block235 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s235 := windowPlan_sound Bad leaf next leaf_sound step_sound p235 [s235] accepted235 s235 List.mem_cons_self

private def p239 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted239 : windowPlan leaf next p239 [s239] = true := by decide +kernel

#print axioms accepted239

private theorem block239 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s239 := windowPlan_sound Bad leaf next leaf_sound step_sound p239 [s239] accepted239 s239 List.mem_cons_self

private def p240 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted240 : windowPlan leaf next p240 [s240] = true := by decide +kernel

#print axioms accepted240

private theorem block240 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s240 := windowPlan_sound Bad leaf next leaf_sound step_sound p240 [s240] accepted240 s240 List.mem_cons_self

private def p241 : List ℕ := [524222]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted241 : windowPlan leaf next p241 [s241] = true := by decide +kernel

#print axioms accepted241

private theorem block241 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s241 := windowPlan_sound Bad leaf next leaf_sound step_sound p241 [s241] accepted241 s241 List.mem_cons_self

private def p242 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted242 : windowPlan leaf next p242 [s242] = true := by decide +kernel

#print axioms accepted242

private theorem block242 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s242 := windowPlan_sound Bad leaf next leaf_sound step_sound p242 [s242] accepted242 s242 List.mem_cons_self

private def p243 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted243 : windowPlan leaf next p243 [s243] = true := by decide +kernel

#print axioms accepted243

private theorem block243 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s243 := windowPlan_sound Bad leaf next leaf_sound step_sound p243 [s243] accepted243 s243 List.mem_cons_self

private def p244 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted244 : windowPlan leaf next p244 [s244] = true := by decide +kernel

#print axioms accepted244

private theorem block244 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s244 := windowPlan_sound Bad leaf next leaf_sound step_sound p244 [s244] accepted244 s244 List.mem_cons_self

private def p245 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted245 : windowPlan leaf next p245 [s245] = true := by decide +kernel

#print axioms accepted245

private theorem block245 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s245 := windowPlan_sound Bad leaf next leaf_sound step_sound p245 [s245] accepted245 s245 List.mem_cons_self

private def p246 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted246 : windowPlan leaf next p246 [s246] = true := by decide +kernel

#print axioms accepted246

private theorem block246 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s246 := windowPlan_sound Bad leaf next leaf_sound step_sound p246 [s246] accepted246 s246 List.mem_cons_self

private def p247 : List ℕ := [524222]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted247 : windowPlan leaf next p247 [s247] = true := by decide +kernel

#print axioms accepted247

private theorem block247 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s247 := windowPlan_sound Bad leaf next leaf_sound step_sound p247 [s247] accepted247 s247 List.mem_cons_self

private def p248 : List ℕ := [524222]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted248 : windowPlan leaf next p248 [s248] = true := by decide +kernel

#print axioms accepted248

private theorem block248 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s248 := windowPlan_sound Bad leaf next leaf_sound step_sound p248 [s248] accepted248 s248 List.mem_cons_self

private def p249 : List ℕ := [524222,0,1048574,0,1048574,2653605,0,0,3265953,0,0,3087775,0,0,3949427,0,0,1048574,14089520,1048574,9432001,37688826,1,1048574,3281770,0,0,4440006,0,0,5391134,0,0,6087932,1,6064535,12728086,10609999,6087932,24239850,0,187042989,42383946,6087932,16973288,0,0,0,39657650,168517386,19311315064,158059101338,0,322770951764,363107561798,9632639]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted249 : windowPlan leaf next p249 [s249] = true := by decide +kernel

#print axioms accepted249

private theorem block249 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s249 := windowPlan_sound Bad leaf next leaf_sound step_sound p249 [s249] accepted249 s249 List.mem_cons_self

private def p305 : List ℕ := [524222,1048574,0,3281224,0,0,4146394,0,0,3889915,0,0,5168383,8338465,7697872,1048574,12843906,10468303,356540547,33554168,1048574,17849881,328862855,1048574,4298531,0,0,6087932,0,0,6087932,0,17851298,6087932,1,1,45579574,142078156,6087932,18381684,0,0,0,31627807,19830053,364337523,6087932,19835142,0,25977696,0,51241967,159497813,1477273348,150964028,503345665,0,0,0,639681050,1359747824,7793822384,84100500142,1,5026935023,56588929146,25421765984,42244806088,31676585877,62876324586,120686545798,33554168,0,0,149113205,183724327,201325002,0,469139527,2101438793,639638122,329340852,20902760,2096894,16962289,33554168,128353704,10951466354,167618115,6382945334,28909689316,25699092677,34488068718,86279952024,51063562664,308183209610,570213325287,550374358041]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted305 : windowPlan leaf next p305 [s305] = true := by decide +kernel

#print axioms accepted305

private theorem block305 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s305 := windowPlan_sound Bad leaf next leaf_sound step_sound p305 [s305] accepted305 s305 List.mem_cons_self

private def p403 : List ℕ := [1048574,69290379]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted403 : windowPlan leaf next p403 [s403] = true := by decide +kernel

#print axioms accepted403

private theorem block403 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s403 := windowPlan_sound Bad leaf next leaf_sound step_sound p403 [s403] accepted403 s403 List.mem_cons_self

private def p405 : List ℕ := [1048574,0,0,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted405 : windowPlan leaf next p405 [s405] = true := by decide +kernel

#print axioms accepted405

private theorem block405 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s405 := windowPlan_sound Bad leaf next leaf_sound step_sound p405 [s405] accepted405 s405 List.mem_cons_self

private def p409 : List ℕ := [6087932,0,0,0,24879476,19940813,27098185,49348453,186470211,65137450,2217899896,67417807,630000833]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted409 : windowPlan leaf next p409 [s409] = true := by decide +kernel

#print axioms accepted409

private theorem block409 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s409 := windowPlan_sound Bad leaf next leaf_sound step_sound p409 [s409] accepted409 s409 List.mem_cons_self

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem expanded238 : next s238 144061 = some [s239,s240,s241,s242,s243,s244,s245,s246,s247,s248,s249,s305,s403,s405,s409] := by decide +kernel

#print axioms expanded238

private theorem block238 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s238 := by
  intro bad
  obtain ⟨q,member,still⟩ := step_sound s238 144061 [s239,s240,s241,s242,s243,s244,s245,s246,s247,s248,s249,s305,s403,s405,s409] expanded238 bad
  have all_closed : ∀ q ∈ [s239,s240,s241,s242,s243,s244,s245,s246,s247,s248,s249,s305,s403,s405,s409], ¬ Bad q := (closed_cons (block239 Bad leaf_sound step_sound) (closed_cons (block240 Bad leaf_sound step_sound) (closed_cons (block241 Bad leaf_sound step_sound) (closed_cons (block242 Bad leaf_sound step_sound) (closed_cons (block243 Bad leaf_sound step_sound) (closed_cons (block244 Bad leaf_sound step_sound) (closed_cons (block245 Bad leaf_sound step_sound) (closed_cons (block246 Bad leaf_sound step_sound) (closed_cons (block247 Bad leaf_sound step_sound) (closed_cons (block248 Bad leaf_sound step_sound) (closed_cons (block249 Bad leaf_sound step_sound) (closed_cons (block305 Bad leaf_sound step_sound) (closed_cons (block403 Bad leaf_sound step_sound) (closed_cons (block405 Bad leaf_sound step_sound) (closed_cons (block409 Bad leaf_sound step_sound) closed_nil)))))))))))))))
  exact all_closed q member still

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem expanded229 : next s229 15137 = some [s230,s231,s232,s233,s234,s235,s238] := by decide +kernel

#print axioms expanded229

private theorem block229 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s229 := by
  intro bad
  obtain ⟨q,member,still⟩ := step_sound s229 15137 [s230,s231,s232,s233,s234,s235,s238] expanded229 bad
  have all_closed : ∀ q ∈ [s230,s231,s232,s233,s234,s235,s238], ¬ Bad q := (closed_cons (block230 Bad leaf_sound step_sound) (closed_cons (block231 Bad leaf_sound step_sound) (closed_cons (block232 Bad leaf_sound step_sound) (closed_cons (block233 Bad leaf_sound step_sound) (closed_cons (block234 Bad leaf_sound step_sound) (closed_cons (block235 Bad leaf_sound step_sound) (closed_cons (block238 Bad leaf_sound step_sound) closed_nil)))))))
  exact all_closed q member still

private def p422 : List ℕ := [210819]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted422 : windowPlan leaf next p422 [s422] = true := by decide +kernel

#print axioms accepted422

private theorem block422 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s422 := windowPlan_sound Bad leaf next leaf_sound step_sound p422 [s422] accepted422 s422 List.mem_cons_self

private def p423 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted423 : windowPlan leaf next p423 [s423] = true := by decide +kernel

#print axioms accepted423

private theorem block423 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s423 := windowPlan_sound Bad leaf next leaf_sound step_sound p423 [s423] accepted423 s423 List.mem_cons_self

private def p424 : List ℕ := [7369]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted424 : windowPlan leaf next p424 [s424] = true := by decide +kernel

#print axioms accepted424

private theorem block424 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s424 := windowPlan_sound Bad leaf next leaf_sound step_sound p424 [s424] accepted424 s424 List.mem_cons_self

private def p425 : List ℕ := [11616,47534,23774,133234,47534,144062,144062,144062,1003917,1048574,1048574,144062,547553,979952,5697761,1048574,5492921,11345858,1048574,5706519,8598484,29304704]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted425 : windowPlan leaf next p425 [s425] = true := by decide +kernel

#print axioms accepted425

private theorem block425 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s425 := windowPlan_sound Bad leaf next leaf_sound step_sound p425 [s425] accepted425 s425 List.mem_cons_self

private def p447 : List ℕ := [9640,0,39886,0,47534,144062,1048574,40825,0,47534,144062,482456,0,310141,47534,144062,9423392,144062,524222,1048574,23910916,1,524222,1048574,6124063,1048574,22504226,214799264,1,72385442,536866808,536866808,1048574,206156002,231210113,877493822,877493822,5380788857,15009154379,6386876414,41587789534,28418310086,0,1,1048574,12930326,90008845,1026389278,33554168,353383636,179072240,0,621257628,179679103,297837210,629556593,23886368,471256252,524222,1048574,5970506,6900048,1,11721308,63428167,69343334,223010990,1521134,34062622,34108734,1048574,11449341,72385442,59431076]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted447 : windowPlan leaf next p447 [s447] = true := by decide +kernel

#print axioms accepted447

private theorem block447 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s447 := windowPlan_sound Bad leaf next leaf_sound step_sound p447 [s447] accepted447 s447 List.mem_cons_self

private def p522 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted522 : windowPlan leaf next p522 [s522] = true := by decide +kernel

#print axioms accepted522

private theorem block522 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s522 := windowPlan_sound Bad leaf next leaf_sound step_sound p522 [s522] accepted522 s522 List.mem_cons_self

private def p523 : List ℕ := [51532]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted523 : windowPlan leaf next p523 [s523] = true := by decide +kernel

#print axioms accepted523

private theorem block523 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s523 := windowPlan_sound Bad leaf next leaf_sound step_sound p523 [s523] accepted523 s523 List.mem_cons_self

private def p524 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted524 : windowPlan leaf next p524 [s524] = true := by decide +kernel

#print axioms accepted524

private theorem block524 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s524 := windowPlan_sound Bad leaf next leaf_sound step_sound p524 [s524] accepted524 s524 List.mem_cons_self

private def p525 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted525 : windowPlan leaf next p525 [s525] = true := by decide +kernel

#print axioms accepted525

private theorem block525 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s525 := windowPlan_sound Bad leaf next leaf_sound step_sound p525 [s525] accepted525 s525 List.mem_cons_self

private def p526 : List ℕ := [72522]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted526 : windowPlan leaf next p526 [s526] = true := by decide +kernel

#print axioms accepted526

private theorem block526 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s526 := windowPlan_sound Bad leaf next leaf_sound step_sound p526 [s526] accepted526 s526 List.mem_cons_self

private def p527 : List ℕ := [128512,1048574,1048574,5997141,11460369,140567972,524222,1048574,1048574,6344493,10203541,126309605,116353461,22799234,1048574,5744107,9825827,57843851,74274082,4585695902,20498403,110564256,174424507,1372815799,247959409,1385919297,5897685632,4723617554,524222,1048574,6462745,13290076,1048574,9624965,1048574,14881434,12708144,52416931,1048574,19765175,192966254,219805331,1213322953,1048574,9344981,8020672,18511321,536866808,4736045319,29741242866,33456500946,19867759835,0,0,23493210471,33458815364,37173797887,51860876164,248920668549,276431162473,75937898150,1048574,13282489,10508154,33554168,1292123022,31630609,8855755804,12401426,536866808,4639536241,0,1,1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted527 : windowPlan leaf next p527 [s527] = true := by decide +kernel

#print axioms accepted527

private theorem block527 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s527 := windowPlan_sound Bad leaf next leaf_sound step_sound p527 [s527] accepted527 s527 List.mem_cons_self

private def p601 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted601 : windowPlan leaf next p601 [s601] = true := by decide +kernel

#print axioms accepted601

private theorem block601 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s601 := windowPlan_sound Bad leaf next leaf_sound step_sound p601 [s601] accepted601 s601 List.mem_cons_self

private def p602 : List ℕ := [91262,835470,803086,33554168,172882025,273585513,524222,1048574,1048574,6493964,9611579,63130512,22507662,1077214220,9272752]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted602 : windowPlan leaf next p602 [s602] = true := by decide +kernel

#print axioms accepted602

private theorem block602 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s602 := windowPlan_sound Bad leaf next leaf_sound step_sound p602 [s602] accepted602 s602 List.mem_cons_self

private def p617 : List ℕ := [47534]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted617 : windowPlan leaf next p617 [s617] = true := by decide +kernel

#print axioms accepted617

private theorem block617 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s617 := windowPlan_sound Bad leaf next leaf_sound step_sound p617 [s617] accepted617 s617 List.mem_cons_self

private def p618 : List ℕ := [47534,273973,925086,1048574,0,0,608855]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted618 : windowPlan leaf next p618 [s618] = true := by decide +kernel

#print axioms accepted618

private theorem block618 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s618 := windowPlan_sound Bad leaf next leaf_sound step_sound p618 [s618] accepted618 s618 List.mem_cons_self

private def p625 : List ℕ := [47534,1048574]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted625 : windowPlan leaf next p625 [s625] = true := by decide +kernel

#print axioms accepted625

private theorem block625 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s625 := windowPlan_sound Bad leaf next leaf_sound step_sound p625 [s625] accepted625 s625 List.mem_cons_self

private def p627 : List ℕ := [47534,158638,0,202071,0,514499,0,1048574,3750394,0,5342848,1048574,16583925,1048574,8127120]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted627 : windowPlan leaf next p627 [s627] = true := by decide +kernel

#print axioms accepted627

private theorem block627 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s627 := windowPlan_sound Bad leaf next leaf_sound step_sound p627 [s627] accepted627 s627 List.mem_cons_self

private def p642 : List ℕ := [524222,0,1048574,0,1048574,0,0,1048574,0,1048574,7773602,1048574,3020364,0,0,4442288,0,0,1048574,25399350,1048574,0,4805194,0,0,5405453,0,8744622,6291438,38403302,89095396,78162531,0,0,0,0,119347692,7712278,1048574,4563422,4563422,24423473,38392560,89722776,18253694,18253694,114532253,531000587,48597260764,1003749055174,4563422,33621890,78662710,1048574,0,2872049,0,0,3465342,0,4782417,1048574,6514924,11714275,230174387,11487740177,1048574,7782697,28922256,213962612,1048574,0,3821873,0,0,4559748,0,0,7974749,269509780,3490889908,28927039,5210733,0,8893720,6291438,19947485,0,110572074,0,0,312741375,3806772391,33043078,6291438,48872122,76436681,0,0,469270108,778821614,1521134,49772861,2096894,13749401,33554168,287302257,2605239964,76227995,0,0,0,622851322,460715464,778821614,778821614,7241063428,58500479110,1,197856688911]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted642 : windowPlan leaf next p642 [s642] = true := by decide +kernel

#print axioms accepted642

private theorem block642 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s642 := windowPlan_sound Bad leaf next leaf_sound step_sound p642 [s642] accepted642 s642 List.mem_cons_self

private def p762 : List ℕ := [82886]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted762 : windowPlan leaf next p762 [s762] = true := by decide +kernel

#print axioms accepted762

private theorem block762 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s762 := windowPlan_sound Bad leaf next leaf_sound step_sound p762 [s762] accepted762 s762 List.mem_cons_self

private def p763 : List ℕ := [144062,0,1018766,33554168,222695452,4292678901,0,0,645021,1048574,1048574,0,4564412,10878540,9075942]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted763 : windowPlan leaf next p763 [s763] = true := by decide +kernel

#print axioms accepted763

private theorem block763 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s763 := windowPlan_sound Bad leaf next leaf_sound step_sound p763 [s763] accepted763 s763 List.mem_cons_self

private def p778 : List ℕ := [144062,524222,524222,1048574,9129854,1,524222,0,1048574,0,1048574,0,0,1048574,5651640,1048574,3900044,0,0,4387292,0,6357735,6291438,21459600,0,0,0,61458327,0,126141383,33046944,732600984,19488735,1048574,23504193,2096894,9129854,128351087,524222,1048574,0,1048574,5498542,1048574,7629161,1048574,1,0,0,5150015,10030277,8718280,6291438,65166308,528956100,434244764,1,1048574,3919494,0,0,5347385,0,10397029,6291438,22507632,29273179,40714517,12581358,0,68417087,100663098,0,1606381219,535396984734,1,2096894,7415916,22717429,1,12581358,50831714,0,0,2096894,13334566,18259964,65014564,160673088,434244764,1382850707,0,0,0,13148966174,517746093,1754098904,0,4490681032,6232735742,1,12465471482,188556183312]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted778 : windowPlan leaf next p778 [s778] = true := by decide +kernel

#print axioms accepted778

private theorem block778 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s778 := windowPlan_sound Bad leaf next leaf_sound step_sound p778 [s778] accepted778 s778 List.mem_cons_self

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem expanded521 : next s521 16381 = some [s522,s523,s524,s525,s526,s527,s601,s602,s617,s618,s625,s627,s642,s762,s763,s778] := by decide +kernel

#print axioms expanded521

private theorem block521 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s521 := by
  intro bad
  obtain ⟨q,member,still⟩ := step_sound s521 16381 [s522,s523,s524,s525,s526,s527,s601,s602,s617,s618,s625,s627,s642,s762,s763,s778] expanded521 bad
  have all_closed : ∀ q ∈ [s522,s523,s524,s525,s526,s527,s601,s602,s617,s618,s625,s627,s642,s762,s763,s778], ¬ Bad q := (closed_cons (block522 Bad leaf_sound step_sound) (closed_cons (block523 Bad leaf_sound step_sound) (closed_cons (block524 Bad leaf_sound step_sound) (closed_cons (block525 Bad leaf_sound step_sound) (closed_cons (block526 Bad leaf_sound step_sound) (closed_cons (block527 Bad leaf_sound step_sound) (closed_cons (block601 Bad leaf_sound step_sound) (closed_cons (block602 Bad leaf_sound step_sound) (closed_cons (block617 Bad leaf_sound step_sound) (closed_cons (block618 Bad leaf_sound step_sound) (closed_cons (block625 Bad leaf_sound step_sound) (closed_cons (block627 Bad leaf_sound step_sound) (closed_cons (block642 Bad leaf_sound step_sound) (closed_cons (block762 Bad leaf_sound step_sound) (closed_cons (block763 Bad leaf_sound step_sound) (closed_cons (block778 Bad leaf_sound step_sound) closed_nil))))))))))))))))
  exact all_closed q member still

private def p881 : List ℕ := [5186]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted881 : windowPlan leaf next p881 [s881] = true := by decide +kernel

#print axioms accepted881

private theorem block881 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s881 := windowPlan_sound Bad leaf next leaf_sound step_sound p881 [s881] accepted881 s881 List.mem_cons_self

private def p882 : List ℕ := [5867]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted882 : windowPlan leaf next p882 [s882] = true := by decide +kernel

#print axioms accepted882

private theorem block882 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s882 := windowPlan_sound Bad leaf next leaf_sound step_sound p882 [s882] accepted882 s882 List.mem_cons_self

private def p883 : List ℕ := [7934,16382]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted883 : windowPlan leaf next p883 [s883] = true := by decide +kernel

#print axioms accepted883

private theorem block883 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s883 := windowPlan_sound Bad leaf next leaf_sound step_sound p883 [s883] accepted883 s883 List.mem_cons_self

private def p885 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted885 : windowPlan leaf next p885 [s885] = true := by decide +kernel

#print axioms accepted885

private theorem block885 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s885 := windowPlan_sound Bad leaf next leaf_sound step_sound p885 [s885] accepted885 s885 List.mem_cons_self

private def p886 : List ℕ := [8265]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted886 : windowPlan leaf next p886 [s886] = true := by decide +kernel

#print axioms accepted886

private theorem block886 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s886 := windowPlan_sound Bad leaf next leaf_sound step_sound p886 [s886] accepted886 s886 List.mem_cons_self

private def p887 : List ℕ := [11554,81009,299818]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted887 : windowPlan leaf next p887 [s887] = true := by decide +kernel

#print axioms accepted887

private theorem block887 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s887 := windowPlan_sound Bad leaf next leaf_sound step_sound p887 [s887] accepted887 s887 List.mem_cons_self

private def p890 : List ℕ := [16382,104284,378779]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted890 : windowPlan leaf next p890 [s890] = true := by decide +kernel

#print axioms accepted890

private theorem block890 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s890 := windowPlan_sound Bad leaf next leaf_sound step_sound p890 [s890] accepted890 s890 List.mem_cons_self

private def p893 : List ℕ := [8836,43699]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted893 : windowPlan leaf next p893 [s893] = true := by decide +kernel

#print axioms accepted893

private theorem block893 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s893 := windowPlan_sound Bad leaf next leaf_sound step_sound p893 [s893] accepted893 s893 List.mem_cons_self

private def p895 : List ℕ := [7934,16382,16382,0,16382,16382,0,0,16382,54581,0,0,16382,63306,0,126260,0,320452,0,0,0,466717,1048574,1048574,6473955,28376125,1048574,4800445,1048574,18017191,20263860,28341560,16382,122692,557979,1048574,12962346,5914472,16414875,125970605,9479956,343900961,8810726963,23852446,16382,162730,177774,1048574]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted895 : windowPlan leaf next p895 [s895] = true := by decide +kernel

#print axioms accepted895

private theorem block895 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s895 := windowPlan_sound Bad leaf next leaf_sound step_sound p895 [s895] accepted895 s895 List.mem_cons_self

private def p944 : List ℕ := [16382]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted944 : windowPlan leaf next p944 [s944] = true := by decide +kernel

#print axioms accepted944

private theorem block944 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s944 := windowPlan_sound Bad leaf next leaf_sound step_sound p944 [s944] accepted944 s944 List.mem_cons_self

private def p945 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted945 : windowPlan leaf next p945 [s945] = true := by decide +kernel

#print axioms accepted945

private theorem block945 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s945 := windowPlan_sound Bad leaf next leaf_sound step_sound p945 [s945] accepted945 s945 List.mem_cons_self

private def p946 : List ℕ := [16382,220664,524222,1048574,13750679,184328236,524222,1048574,6349412,1048574,16699652,18782400,3856116710,1048574,13385917,76018123,33554168,5442594728]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted946 : windowPlan leaf next p946 [s946] = true := by decide +kernel

#print axioms accepted946

private theorem block946 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s946 := windowPlan_sound Bad leaf next leaf_sound step_sound p946 [s946] accepted946 s946 List.mem_cons_self

private def p964 : List ℕ := [16382,220664,524222,524222,1048574,1048574,1048574,49217528,98435054,1087994609,13105496,0,49217528,1206332351,98435054,1150793491,524222,1048574,7933199,13371287,0,0,164749980,536866808,116828404,243546867,33554168,98435054,98435054,536866808,6386876414,46682967921,230408007,536866808,4977527292,20517226678,0,0,146415332,420820641,284211166,1048574,7094605,11595467,0,75906552,98435054,735610114,11368300,0,117817110,30073141,98435054,2341572145,98435054,1210439171,433937641,290134283,25424152,524222,1048574,8389514,9286037,18876134,0,98435054,18281450,109177993,98435054,2591498073,29329176327,135078501730,4946559567175,6386843384,65093675724,7742929167,85843441,98435054,1088125678,98435054,1038193470,2550308740,24796706028,103461770906,76851669913,536866808,523276137,16497471]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted964 : windowPlan leaf next p964 [s964] = true := by decide +kernel

#print axioms accepted964

private theorem block964 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s964 := windowPlan_sound Bad leaf next leaf_sound step_sound p964 [s964] accepted964 s964 List.mem_cons_self

private def p1052 : List ℕ := [16382,1048574,9718537,30719512,16489847,524222,1048574,1048574,1048574,8776637,10028933,107119556,1048574,6006987,9357950,57305484,18524669,1048574,6182039,9193653,65829321,62309255,514890131,15938709,58590381,82936790]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1052 : windowPlan leaf next p1052 [s1052] = true := by decide +kernel

#print axioms accepted1052

private theorem block1052 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1052 := windowPlan_sound Bad leaf next leaf_sound step_sound p1052 [s1052] accepted1052 s1052 List.mem_cons_self

private def p1078 : List ℕ := [16382,507902,0,1048574,1048574,1048574,1048574,1048574,5841466,1,0,1048574,6261853,9991473,93679838,1939205836,1048574,11707467,1048574,21627027,16252862,16252862,1048574,3354069,4079015,2096894,14721469,1048574,5840000,8958881,16252802,0,1048574,4625874,10314455,11601965,41356276,0,0,50088267,91453217,1,1048574,6715835,11701579,33554168,1271597107,12597350,0,51115848,94937899,76021176,98435054,777514775,1300683043,5304979606,746518197,1317128426,4133853806,158282230,1965504388,1,7728364200,86687675868,1,16252862,94995323,543291170,1345919309,2262139566,76057991,98435054,781383119,1311544977,5490436536,750083549,1328267940,4245603679,1240259742,158441912,1,1,743832581,2041490418,1292551973]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1078 : windowPlan leaf next p1078 [s1078] = true := by decide +kernel

#print axioms accepted1078

private theorem block1078 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1078 := windowPlan_sound Bad leaf next leaf_sound step_sound p1078 [s1078] accepted1078 s1078 List.mem_cons_self

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem expanded943 : next s943 7933 = some [s944,s945,s946,s964,s1052,s1078] := by decide +kernel

#print axioms expanded943

private theorem block943 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s943 := by
  intro bad
  obtain ⟨q,member,still⟩ := step_sound s943 7933 [s944,s945,s946,s964,s1052,s1078] expanded943 bad
  have all_closed : ∀ q ∈ [s944,s945,s946,s964,s1052,s1078], ¬ Bad q := (closed_cons (block944 Bad leaf_sound step_sound) (closed_cons (block945 Bad leaf_sound step_sound) (closed_cons (block946 Bad leaf_sound step_sound) (closed_cons (block964 Bad leaf_sound step_sound) (closed_cons (block1052 Bad leaf_sound step_sound) (closed_cons (block1078 Bad leaf_sound step_sound) closed_nil))))))
  exact all_closed q member still

private def p1163 : List ℕ := [198744,497358,507902,0,0,1048574,7225569,18734625,98435054,1080328170,7491788150]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1163 : windowPlan leaf next p1163 [s1163] = true := by decide +kernel

#print axioms accepted1163

private theorem block1163 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1163 := windowPlan_sound Bad leaf next leaf_sound step_sound p1163 [s1163] accepted1163 s1163 List.mem_cons_self

private def p1174 : List ℕ := [16382]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1174 : windowPlan leaf next p1174 [s1174] = true := by decide +kernel

#print axioms accepted1174

private theorem block1174 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1174 := windowPlan_sound Bad leaf next leaf_sound step_sound p1174 [s1174] accepted1174 s1174 List.mem_cons_self

private def p1176 : List ℕ := [58619]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1176 : windowPlan leaf next p1176 [s1176] = true := by decide +kernel

#print axioms accepted1176

private theorem block1176 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1176 := windowPlan_sound Bad leaf next leaf_sound step_sound p1176 [s1176] accepted1176 s1176 List.mem_cons_self

private def p1177 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1177 : windowPlan leaf next p1177 [s1177] = true := by decide +kernel

#print axioms accepted1177

private theorem block1177 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1177 := windowPlan_sound Bad leaf next leaf_sound step_sound p1177 [s1177] accepted1177 s1177 List.mem_cons_self

private def p1178 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1178 : windowPlan leaf next p1178 [s1178] = true := by decide +kernel

#print axioms accepted1178

private theorem block1178 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1178 := windowPlan_sound Bad leaf next leaf_sound step_sound p1178 [s1178] accepted1178 s1178 List.mem_cons_self

private def p1179 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1179 : windowPlan leaf next p1179 [s1179] = true := by decide +kernel

#print axioms accepted1179

private theorem block1179 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1179 := windowPlan_sound Bad leaf next leaf_sound step_sound p1179 [s1179] accepted1179 s1179 List.mem_cons_self

private def p1180 : List ℕ := [263769]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1180 : windowPlan leaf next p1180 [s1180] = true := by decide +kernel

#print axioms accepted1180

private theorem block1180 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1180 := windowPlan_sound Bad leaf next leaf_sound step_sound p1180 [s1180] accepted1180 s1180 List.mem_cons_self

private def p1181 : List ℕ := [70521]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1181 : windowPlan leaf next p1181 [s1181] = true := by decide +kernel

#print axioms accepted1181

private theorem block1181 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1181 := windowPlan_sound Bad leaf next leaf_sound step_sound p1181 [s1181] accepted1181 s1181 List.mem_cons_self

private def p1182 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1182 : windowPlan leaf next p1182 [s1182] = true := by decide +kernel

#print axioms accepted1182

private theorem block1182 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1182 := windowPlan_sound Bad leaf next leaf_sound step_sound p1182 [s1182] accepted1182 s1182 List.mem_cons_self

private def p1183 : List ℕ := [193367,560990,0,0,1048574,10146381,248369294]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1183 : windowPlan leaf next p1183 [s1183] = true := by decide +kernel

#print axioms accepted1183

private theorem block1183 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1183 := windowPlan_sound Bad leaf next leaf_sound step_sound p1183 [s1183] accepted1183 s1183 List.mem_cons_self

private def p1190 : List ℕ := [1048574,5559398,4277661,55741508]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1190 : windowPlan leaf next p1190 [s1190] = true := by decide +kernel

#print axioms accepted1190

private theorem block1190 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1190 := windowPlan_sound Bad leaf next leaf_sound step_sound p1190 [s1190] accepted1190 s1190 List.mem_cons_self

private def p1194 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1194 : windowPlan leaf next p1194 [s1194] = true := by decide +kernel

#print axioms accepted1194

private theorem block1194 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1194 := windowPlan_sound Bad leaf next leaf_sound step_sound p1194 [s1194] accepted1194 s1194 List.mem_cons_self

private def p1195 : List ℕ := [184003]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1195 : windowPlan leaf next p1195 [s1195] = true := by decide +kernel

#print axioms accepted1195

private theorem block1195 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1195 := windowPlan_sound Bad leaf next leaf_sound step_sound p1195 [s1195] accepted1195 s1195 List.mem_cons_self

private def p1196 : List ℕ := [391354]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1196 : windowPlan leaf next p1196 [s1196] = true := by decide +kernel

#print axioms accepted1196

private theorem block1196 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1196 := windowPlan_sound Bad leaf next leaf_sound step_sound p1196 [s1196] accepted1196 s1196 List.mem_cons_self

private def p1197 : List ℕ := [65873]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1197 : windowPlan leaf next p1197 [s1197] = true := by decide +kernel

#print axioms accepted1197

private theorem block1197 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1197 := windowPlan_sound Bad leaf next leaf_sound step_sound p1197 [s1197] accepted1197 s1197 List.mem_cons_self

private def p1198 : List ℕ := [106102]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1198 : windowPlan leaf next p1198 [s1198] = true := by decide +kernel

#print axioms accepted1198

private theorem block1198 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1198 := windowPlan_sound Bad leaf next leaf_sound step_sound p1198 [s1198] accepted1198 s1198 List.mem_cons_self

private def p1199 : List ℕ := [0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1199 : windowPlan leaf next p1199 [s1199] = true := by decide +kernel

#print axioms accepted1199

private theorem block1199 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1199 := windowPlan_sound Bad leaf next leaf_sound step_sound p1199 [s1199] accepted1199 s1199 List.mem_cons_self

private def p1200 : List ℕ := [137013,374142,0,0,821057,1048574,0,0,0,3823163,0,0,0,0,3690908,0,4822577,6260582,9225422,137875348,0,33554168,98435054,98435054,893856445,3437615946,98435054,1237140281,536866808,333387387,1,6087932,0,100663098,0,0,0,2119673303]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1200 : windowPlan leaf next p1200 [s1200] = true := by decide +kernel

#print axioms accepted1200

private theorem block1200 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1200 := windowPlan_sound Bad leaf next leaf_sound step_sound p1200 [s1200] accepted1200 s1200 List.mem_cons_self

private def p1238 : List ℕ := [524222,1048574,4093485,5414803,7357462,13105369,2096894,40689922,1048574,6997072,1,146482808,0,146482808,472198551,1,0,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1238 : windowPlan leaf next p1238 [s1238] = true := by decide +kernel

#print axioms accepted1238

private theorem block1238 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1238 := windowPlan_sound Bad leaf next leaf_sound step_sound p1238 [s1238] accepted1238 s1238 List.mem_cons_self

private def p1256 : List ℕ := [524222,1048574,1048574,5395640,1048574,13782446502,50333412794,10582436,12739643512,342067079704]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1256 : windowPlan leaf next p1256 [s1256] = true := by decide +kernel

#print axioms accepted1256

private theorem block1256 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1256 := windowPlan_sound Bad leaf next leaf_sound step_sound p1256 [s1256] accepted1256 s1256 List.mem_cons_self

private def p1266 : List ℕ := [282489]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1266 : windowPlan leaf next p1266 [s1266] = true := by decide +kernel

#print axioms accepted1266

private theorem block1266 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1266 := windowPlan_sound Bad leaf next leaf_sound step_sound p1266 [s1266] accepted1266 s1266 List.mem_cons_self

private def p1267 : List ℕ := [209242,524222,524222,0,0,0,524222,1048574,9851380,0,0,1037257,1048574,6949958,104100396,1048574,0,1048574,3396370,4332588,3934651,0,4331741,0,5381080,4955555,0,0,0,20434818,281911009,6291438,21722358,0,30497150,58752863,35218163,74111577,1,1180657486,3812424482122,1,1064076054584,6403424415695,6204523267290,48955765,242409050,442033429,12884862974,139255827,2148758972,361525881,3543368307,18612564,85247272,124514983,795333652,8191037826,1793622014,1793622014,7173174374,64222043122,1048574,6298322,28435462,1048574,23611677,138551728,336302402,1623646320,1,3245178130,12597568034,12597568034,38719893643,52267680964]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1267 : windowPlan leaf next p1267 [s1267] = true := by decide +kernel

#print axioms accepted1267

private theorem block1267 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1267 := windowPlan_sound Bad leaf next leaf_sound step_sound p1267 [s1267] accepted1267 s1267 List.mem_cons_self

private def p1343 : List ℕ := [199623,524222,1048574,4994200,7111339,8282025,16358160,98435054,660809997,829354292,4108100427,98435054,455684828,1883696607,1,13884917,0,52524825,87687917,98435054,803148751,302729236,49217528,98435054,807796073,1,733303902,3116778242,837251,0,1048574,1048574,4155881]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1343 : windowPlan leaf next p1343 [s1343] = true := by decide +kernel

#print axioms accepted1343

private theorem block1343 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1343 := windowPlan_sound Bad leaf next leaf_sound step_sound p1343 [s1343] accepted1343 s1343 List.mem_cons_self

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem expanded1175 : next s1175 16381 = some [s1176,s1177,s1178,s1179,s1180,s1181,s1182,s1183,s1190,s1194,s1195,s1196,s1197,s1198,s1199,s1200,s1238,s1256,s1266,s1267,s1343] := by decide +kernel

#print axioms expanded1175

private theorem block1175 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1175 := by
  intro bad
  obtain ⟨q,member,still⟩ := step_sound s1175 16381 [s1176,s1177,s1178,s1179,s1180,s1181,s1182,s1183,s1190,s1194,s1195,s1196,s1197,s1198,s1199,s1200,s1238,s1256,s1266,s1267,s1343] expanded1175 bad
  have all_closed : ∀ q ∈ [s1176,s1177,s1178,s1179,s1180,s1181,s1182,s1183,s1190,s1194,s1195,s1196,s1197,s1198,s1199,s1200,s1238,s1256,s1266,s1267,s1343], ¬ Bad q := (closed_cons (block1176 Bad leaf_sound step_sound) (closed_cons (block1177 Bad leaf_sound step_sound) (closed_cons (block1178 Bad leaf_sound step_sound) (closed_cons (block1179 Bad leaf_sound step_sound) (closed_cons (block1180 Bad leaf_sound step_sound) (closed_cons (block1181 Bad leaf_sound step_sound) (closed_cons (block1182 Bad leaf_sound step_sound) (closed_cons (block1183 Bad leaf_sound step_sound) (closed_cons (block1190 Bad leaf_sound step_sound) (closed_cons (block1194 Bad leaf_sound step_sound) (closed_cons (block1195 Bad leaf_sound step_sound) (closed_cons (block1196 Bad leaf_sound step_sound) (closed_cons (block1197 Bad leaf_sound step_sound) (closed_cons (block1198 Bad leaf_sound step_sound) (closed_cons (block1199 Bad leaf_sound step_sound) (closed_cons (block1200 Bad leaf_sound step_sound) (closed_cons (block1238 Bad leaf_sound step_sound) (closed_cons (block1256 Bad leaf_sound step_sound) (closed_cons (block1266 Bad leaf_sound step_sound) (closed_cons (block1267 Bad leaf_sound step_sound) (closed_cons (block1343 Bad leaf_sound step_sound) closed_nil)))))))))))))))))))))
  exact all_closed q member still

private def p1376 : List ℕ := [419748]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1376 : windowPlan leaf next p1376 [s1376] = true := by decide +kernel

#print axioms accepted1376

private theorem block1376 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1376 := windowPlan_sound Bad leaf next leaf_sound step_sound p1376 [s1376] accepted1376 s1376 List.mem_cons_self

private def p1377 : List ℕ := [7934,16382,16382,16382,111756,125734,384341,996024,1,3982985,8444176,32243774,0,16382,61591,120369,16382,119616,1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem accepted1377 : windowPlan leaf next p1377 [s1377] = true := by decide +kernel

#print axioms accepted1377

private theorem block1377 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s1377 := windowPlan_sound Bad leaf next leaf_sound step_sound p1377 [s1377] accepted1377 s1377 List.mem_cons_self

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem expanded0 : next s0 1723 = some [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s16,s17,s18,s19,s20,s21,s22,s24,s25,s108,s109,s110,s122,s123,s124,s125,s126,s143,s149,s151,s152,s153,s154,s155,s156,s157,s161,s162,s199,s211,s212,s213,s214,s215,s216,s219,s220,s229,s422,s423,s424,s425,s447,s521,s881,s882,s883,s885,s886,s887,s890,s893,s895,s943,s1163,s1174,s1175,s1376,s1377] := by decide +kernel

#print axioms expanded0

theorem block0 (Bad : State → Prop)
    (leaf_sound : ∀ s, leaf s = true → ¬ Bad s)
    (step_sound : ∀ s T kids, next s T = some kids → Bad s → ∃ k ∈ kids, Bad k) :
    ¬ Bad s0 := by
  intro bad
  obtain ⟨q,member,still⟩ := step_sound s0 1723 [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s16,s17,s18,s19,s20,s21,s22,s24,s25,s108,s109,s110,s122,s123,s124,s125,s126,s143,s149,s151,s152,s153,s154,s155,s156,s157,s161,s162,s199,s211,s212,s213,s214,s215,s216,s219,s220,s229,s422,s423,s424,s425,s447,s521,s881,s882,s883,s885,s886,s887,s890,s893,s895,s943,s1163,s1174,s1175,s1376,s1377] expanded0 bad
  have all_closed : ∀ q ∈ [s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s16,s17,s18,s19,s20,s21,s22,s24,s25,s108,s109,s110,s122,s123,s124,s125,s126,s143,s149,s151,s152,s153,s154,s155,s156,s157,s161,s162,s199,s211,s212,s213,s214,s215,s216,s219,s220,s229,s422,s423,s424,s425,s447,s521,s881,s882,s883,s885,s886,s887,s890,s893,s895,s943,s1163,s1174,s1175,s1376,s1377], ¬ Bad q := (closed_cons (block1 Bad leaf_sound step_sound) (closed_cons (block2 Bad leaf_sound step_sound) (closed_cons (block3 Bad leaf_sound step_sound) (closed_cons (block4 Bad leaf_sound step_sound) (closed_cons (block5 Bad leaf_sound step_sound) (closed_cons (block6 Bad leaf_sound step_sound) (closed_cons (block7 Bad leaf_sound step_sound) (closed_cons (block8 Bad leaf_sound step_sound) (closed_cons (block9 Bad leaf_sound step_sound) (closed_cons (block10 Bad leaf_sound step_sound) (closed_cons (block11 Bad leaf_sound step_sound) (closed_cons (block12 Bad leaf_sound step_sound) (closed_cons (block13 Bad leaf_sound step_sound) (closed_cons (block16 Bad leaf_sound step_sound) (closed_cons (block17 Bad leaf_sound step_sound) (closed_cons (block18 Bad leaf_sound step_sound) (closed_cons (block19 Bad leaf_sound step_sound) (closed_cons (block20 Bad leaf_sound step_sound) (closed_cons (block21 Bad leaf_sound step_sound) (closed_cons (block22 Bad leaf_sound step_sound) (closed_cons (block24 Bad leaf_sound step_sound) (closed_cons (block25 Bad leaf_sound step_sound) (closed_cons (block108 Bad leaf_sound step_sound) (closed_cons (block109 Bad leaf_sound step_sound) (closed_cons (block110 Bad leaf_sound step_sound) (closed_cons (block122 Bad leaf_sound step_sound) (closed_cons (block123 Bad leaf_sound step_sound) (closed_cons (block124 Bad leaf_sound step_sound) (closed_cons (block125 Bad leaf_sound step_sound) (closed_cons (block126 Bad leaf_sound step_sound) (closed_cons (block143 Bad leaf_sound step_sound) (closed_cons (block149 Bad leaf_sound step_sound) (closed_cons (block151 Bad leaf_sound step_sound) (closed_cons (block152 Bad leaf_sound step_sound) (closed_cons (block153 Bad leaf_sound step_sound) (closed_cons (block154 Bad leaf_sound step_sound) (closed_cons (block155 Bad leaf_sound step_sound) (closed_cons (block156 Bad leaf_sound step_sound) (closed_cons (block157 Bad leaf_sound step_sound) (closed_cons (block161 Bad leaf_sound step_sound) (closed_cons (block162 Bad leaf_sound step_sound) (closed_cons (block199 Bad leaf_sound step_sound) (closed_cons (block211 Bad leaf_sound step_sound) (closed_cons (block212 Bad leaf_sound step_sound) (closed_cons (block213 Bad leaf_sound step_sound) (closed_cons (block214 Bad leaf_sound step_sound) (closed_cons (block215 Bad leaf_sound step_sound) (closed_cons (block216 Bad leaf_sound step_sound) (closed_cons (block219 Bad leaf_sound step_sound) (closed_cons (block220 Bad leaf_sound step_sound) (closed_cons (block229 Bad leaf_sound step_sound) (closed_cons (block422 Bad leaf_sound step_sound) (closed_cons (block423 Bad leaf_sound step_sound) (closed_cons (block424 Bad leaf_sound step_sound) (closed_cons (block425 Bad leaf_sound step_sound) (closed_cons (block447 Bad leaf_sound step_sound) (closed_cons (block521 Bad leaf_sound step_sound) (closed_cons (block881 Bad leaf_sound step_sound) (closed_cons (block882 Bad leaf_sound step_sound) (closed_cons (block883 Bad leaf_sound step_sound) (closed_cons (block885 Bad leaf_sound step_sound) (closed_cons (block886 Bad leaf_sound step_sound) (closed_cons (block887 Bad leaf_sound step_sound) (closed_cons (block890 Bad leaf_sound step_sound) (closed_cons (block893 Bad leaf_sound step_sound) (closed_cons (block895 Bad leaf_sound step_sound) (closed_cons (block943 Bad leaf_sound step_sound) (closed_cons (block1163 Bad leaf_sound step_sound) (closed_cons (block1174 Bad leaf_sound step_sound) (closed_cons (block1175 Bad leaf_sound step_sound) (closed_cons (block1376 Bad leaf_sound step_sound) (closed_cons (block1377 Bad leaf_sound step_sound) closed_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact all_closed q member still

#print axioms block0

end FleetCertificate.WindowProgramNo281

