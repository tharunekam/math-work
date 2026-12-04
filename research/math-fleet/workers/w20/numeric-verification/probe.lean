import Mathlib

/- Numeric5: fixed Fast scalar soundness, representative per-leaf cases,
then a concrete five-node recursive TieredFast computation. -/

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

#print axioms FleetCertificate.divisorList_complete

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

#print axioms FleetCertificate.potentialChecks_sound

/- Component: certificate/CertificateBoundsFast.lean -/

/- UNCOMPILED ALTERNATIVE. Requires CertificateCore, CertificateEngine and
CertificateBounds earlier in the compilation unit. Existing sources are unchanged.
All code is ordinary functional Lean. The fast validator implies the original
potentialChecks predicate, so its mathematical soundness interface is preserved. -/

namespace FleetCertificate

/-- Proposed prime tokens consumed by d. Correctness of their product is checked
by the validator; membership in the original token list is proved once below. -/
def costTokens : ℕ → List ℕ → List ℕ
  | _, [] => []
  | d, p :: ps =>
      if 1 < p ∧ d % p = 0 then p :: costTokens (d / p) ps
      else costTokens d ps

theorem costTokens_mem (d : ℕ) (ps : List ℕ) {q : ℕ}
    (member : q ∈ costTokens d ps) : q ∈ ps := by
  induction ps generalizing d with
  | nil => simpa only [costTokens] using member
  | cons p ps ih =>
      by_cases hit : 1 < p ∧ d % p = 0
      · have cases : q = p ∨ q ∈ costTokens (d / p) ps := by
          simpa only [costTokens, if_pos hit, List.mem_cons] using member
        rcases cases with rfl | tail
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem p (ih (d / p) tail)
      · have tail : q ∈ costTokens d ps := by
          simpa only [costTokens, if_neg hit] using member
        exact List.mem_cons_of_mem p (ih d tail)

/-- Repeated subproducts are harmless and avoid a quadratic deduplication pass. -/
def subdivisorList (ps : List ℕ) (e : ℕ) : List ℕ := divisorList (costTokens e ps)

theorem subdivisorList_complete (ps : List ℕ) (e : ℕ)
    (primes : ∀ p ∈ ps, p.Prime)
    (product : (costTokens e ps).prod = e) {d : ℕ} (divisor : d ∣ e) :
    d ∈ subdivisorList ps e := by
  have selected_prime : ∀ p ∈ costTokens e ps, p.Prime := by
    intro p hp
    exact primes p (costTokens_mem e ps hp)
  have selected_divisor : d ∣ (costTokens e ps).prod := by
    simpa only [product] using divisor
  exact divisorList_complete (costTokens e ps) selected_prime selected_divisor

private theorem list_all_true_of_forall {α : Type*} (f : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, f x = true) : xs.all f = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have head : f x = true := h x List.mem_cons_self
      have tail : xs.all f = true :=
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [List.all_cons, head, tail] <;> rfl

/-- Validate only genuine sub-divisor transitions. A wrong extraction product
causes rejection before any shorter transition list can be trusted. -/
def potentialChecksFast (ps ds : List ℕ) (C B : ℕ → ℕ) : Bool :=
  ds.all (fun e =>
    decide ((costTokens e ps).prod = e) &&
      (decide (scale ≤ B e) &&
        (subdivisorList ps e).all (fun d =>
          decide (1 < d → C d * B (e / d) ≤ scale * B e))))

theorem potentialChecksFast_implies (ps ds : List ℕ) (C B : ℕ → ℕ)
    (primes : ∀ p ∈ ps, p.Prime)
    (h : potentialChecksFast ps ds C B = true) : potentialChecks ds C B = true := by
  unfold potentialChecks
  apply list_all_true_of_forall
  intro e he
  have row := all_true_of_mem _ _ h he
  have parts : decide ((costTokens e ps).prod = e) = true ∧
      (decide (scale ≤ B e) = true ∧
        (subdivisorList ps e).all (fun d =>
          decide (1 < d → C d * B (e / d) ≤ scale * B e)) = true) := by
    simpa only [Bool.and_eq_true] using row
  have product : (costTokens e ps).prod = e := of_decide_eq_true parts.1
  have transitions : ds.all (fun d =>
      decide (1 < d ∧ d ∣ e → C d * B (e / d) ≤ scale * B e)) = true := by
    apply list_all_true_of_forall
    intro d _
    apply decide_eq_true
    intro hd
    have member := subdivisorList_complete ps e primes product hd.2
    have entry := all_true_of_mem _ _ parts.2.2 member
    have implication : 1 < d → C d * B (e / d) ≤ scale * B e :=
      of_decide_eq_true entry
    exact implication hd.1
  simp only [parts.2.1, transitions] <;> rfl

theorem potentialChecksFast_sound (D : ℕ) (ps ds : List ℕ) (C B : ℕ → ℕ)
    (primes : ∀ p ∈ ps, p.Prime)
    (complete : ∀ e : ℕ, e ∣ D → e ∈ ds)
    (h : potentialChecksFast ps ds C B = true) :
    (∀ e : ℕ, e ∣ D → scale ≤ B e) ∧
    (∀ e : ℕ, e ∣ D → ∀ d : ℕ, 1 < d → d ∣ e →
      C d * B (e / d) ≤ scale * B e) :=
  potentialChecks_sound D ds C B complete
    (potentialChecksFast_implies ps ds C B primes h)

/-- A producer over only sub-divisors; duplicate entries do not change maxima. -/
def nextPotentialFast (ps : List ℕ) (C : ℕ → ℕ)
    (prior : List (ℕ × ℕ)) (e : ℕ) : ℕ :=
  (subdivisorList ps e).foldl (fun B d => if 1 < d then
    max B (ceilDiv (C d * lookup (e / d) prior) scale) else B) scale

def makePotentialsFast (ps ds : List ℕ) (C : ℕ → ℕ) : List (ℕ × ℕ) :=
  ds.foldl (fun prior e => (e, nextPotentialFast ps C prior e) :: prior) []

def makeBoundsFast (composite : ℕ → Bool) (s : State) : BoundsPacket :=
  let ds := sortedDivisors s
  let prices := makePrices composite s ds
  let potentials := makePotentialsFast s.tokens ds (fun d => lookup d prices)
  let pure := roundedPure composite s.lower
  { divisors := ds
    prices := prices
    potentials := potentials
    pure := pure
    combined := ceilDiv (lookup s.budget potentials * pure) scale }

def leafOKFast (composite : ℕ → Bool) (s : State) : Bool :=
  let p := makeBoundsFast composite s
  smallPureCheck composite &&
    priceChecks composite s p.divisors (fun d => lookup d p.prices) &&
    potentialChecksFast s.tokens p.divisors
      (fun d => lookup d p.prices) (fun e => lookup e p.potentials) &&
    purePriceChecks composite s.lower &&
    decide (p.combined * s.needDen < scale * s.needNum)

def searchFast (composite : ℕ → Bool) (fuel : ℕ) (s : State) : Bool :=
  close (leafOKFast composite) (children composite) fuel s

end FleetCertificate

#print axioms FleetCertificate.costTokens_mem

#print axioms FleetCertificate.potentialChecksFast_implies

#print axioms FleetCertificate.potentialChecksFast_sound

/- Component: certificate/CertificateSeparable.lean -/

/- UNCOMPILED EXECUTABLE ALTERNATIVE.
Requires CertificateCore, CertificateEngine, CertificateBounds and the costTokens
utility from CertificateBoundsFast. All proposal code is ordinary structural
recursion over lists and integer arithmetic. A separate cover checker validates
all divisor rows before the resulting cap can accept a leaf. This file does not
claim mathematical leaf soundness until SeparableTokenBound is connected. -/

namespace FleetCertificate

/-- Structural insertion and sorting are used only to propose weights. No
    property of the ordering is trusted by the independent cover checker. -/
def proposalInsert {α : Type} (before : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if before x y then x :: y :: ys else y :: proposalInsert before x ys

def proposalSort {α : Type} (before : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => proposalInsert before x (proposalSort before xs)

structure SeparableRow where
  divisor : ℕ
  factors : List ℕ
  price : ℕ
  deriving Repr

/-- Each row caches the consumed token list and its existing rounded price. -/
def separableRows (ps ds : List ℕ) (prices : List (ℕ × ℕ)) : List SeparableRow :=
  (ds.filter (fun d => decide (1 < d))).map
    (fun d => ⟨d, costTokens d ps, lookup d prices⟩)

/-- Smaller total-token-count / consumed-count is preferred. Ties prefer a
    larger current increment and then the smaller prime, matching the integer
    audit's ascending prime-index rule. All comparisons are cross-multiplied. -/
def preferSeparableToken (ps rs : List ℕ) (weights : List (ℕ × ℕ))
    (candidate incumbent : ℕ) : Bool :=
  let left := ps.count candidate * rs.count incumbent
  let right := ps.count incumbent * rs.count candidate
  decide (left < right ∨ (left = right ∧
    (lookup incumbent weights < lookup candidate weights ∨
      (lookup incumbent weights = lookup candidate weights ∧ candidate < incumbent))))

def chooseSeparableToken (ps rs : List ℕ) (weights : List (ℕ × ℕ)) : ℕ :=
  rs.foldl (fun incumbent candidate =>
    if preferSeparableToken ps rs weights candidate incumbent then candidate else incumbent)
    (rs.headD 0)

def increaseSeparableWeight (q increment : ℕ) (weights : List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  weights.map (fun entry =>
    if entry.1 = q then (entry.1, entry.2 + increment) else entry)

def greedySeparableStep (ps : List ℕ) (weights : List (ℕ × ℕ))
    (row : SeparableRow) : List (ℕ × ℕ) :=
  let covered := (row.factors.map (fun q => lookup q weights)).sum
  let deficit := row.price - scale - covered
  if deficit = 0 then weights else
    let q := chooseSeparableToken ps row.factors weights
    let increment := ceilDiv deficit (row.factors.count q)
    increaseSeparableWeight q increment weights

/-- The initial singleton weights and each subsequent increment are proposals.
    A malformed proposal merely fails separableChecks; it cannot weaken them. -/
def greedySeparableWeights (ps ds : List ℕ) (prices : List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  let keys := proposalSort (fun a b : ℕ => decide (a ≤ b)) ps.eraseDups
  let initial := keys.map (fun q => (q, lookup q prices - scale))
  let rows := proposalSort (fun a b : SeparableRow => decide (a.divisor ≤ b.divisor))
    (separableRows ps ds prices)
  rows.foldl (greedySeparableStep ps) initial

/-- Check each consumed token product and additive coverage. Multiplicative
    coverage follows from the generic nonnegative product-versus-sum lemma. -/
def separableChecks (ps ds : List ℕ) (C W : ℕ → ℕ) : Bool :=
  ds.all (fun d => if 1 < d then
    decide ((costTokens d ps).prod = d ∧
      C d ≤ scale + ((costTokens d ps).map W).sum)
    else true)

theorem separableChecks_sound (ps ds : List ℕ) (C W : ℕ → ℕ)
    (checked : separableChecks ps ds C W = true)
    (d : ℕ) (member : d ∈ ds) (large : 1 < d) :
    (costTokens d ps).prod = d ∧
      C d ≤ scale + ((costTokens d ps).map W).sum := by
  have entry := all_true_of_mem _ _ checked member
  have decision : decide ((costTokens d ps).prod = d ∧
      C d ≤ scale + ((costTokens d ps).map W).sum) = true := by
    simpa only [if_pos large] using entry
  exact of_decide_eq_true decision

/-- Rounded product of the token weights, counting repeated prime tokens. -/
def roundedSeparable (ps : List ℕ) (W : ℕ → ℕ) : ℕ :=
  ps.foldl (fun B q => ceilDiv (B * (scale + W q)) scale) scale

structure SeparablePacket where
  divisors : List ℕ
  prices : List (ℕ × ℕ)
  weights : List (ℕ × ℕ)
  nonpure : ℕ
  pure : ℕ
  combined : ℕ
  deriving Repr

def makeSeparableBounds (composite : ℕ → Bool) (s : State) : SeparablePacket :=
  let ds := sortedDivisors s
  let prices := makePrices composite s ds
  let weights := greedySeparableWeights s.tokens ds prices
  let nonpure := roundedSeparable s.tokens (fun q => lookup q weights)
  let pure := roundedPure composite s.lower
  { divisors := ds
    prices := prices
    weights := weights
    nonpure := nonpure
    pure := pure
    combined := ceilDiv (nonpure * pure) scale }

def leafOKSeparable (composite : ℕ → Bool) (s : State) : Bool :=
  let p := makeSeparableBounds composite s
  smallPureCheck composite &&
    priceChecks composite s p.divisors (fun d => lookup d p.prices) &&
    separableChecks s.tokens p.divisors
      (fun d => lookup d p.prices) (fun q => lookup q p.weights) &&
    purePriceChecks composite s.lower &&
    decide (p.combined * s.needDen < scale * s.needNum)

/-- Attempt the cheap token bound first; retain the original checked DP as the
    fallback for states where separable weights are intrinsically too coarse. -/
def leafOKTiered (composite : ℕ → Bool) (s : State) : Bool :=
  leafOKSeparable composite s || leafOK composite s

def searchTiered (composite : ℕ → Bool) (fuel : ℕ) (s : State) : Bool :=
  close (leafOKTiered composite) (children composite) fuel s

theorem leafOKTiered_sound_of (Bad : State → Prop) (composite : ℕ → Bool)
    (separable_sound : ∀ s, leafOKSeparable composite s = true → ¬ Bad s)
    (ordinary_sound : ∀ s, leafOK composite s = true → ¬ Bad s)
    (s : State) (accepted : leafOKTiered composite s = true) : ¬ Bad s := by
  have cases : leafOKSeparable composite s = true ∨ leafOK composite s = true := by
    simpa only [leafOKTiered, Bool.or_eq_true] using accepted
  rcases cases with hit | fallback
  · exact separable_sound s hit
  · exact ordinary_sound s fallback

end FleetCertificate

#print axioms FleetCertificate.separableChecks_sound

#print axioms FleetCertificate.leafOKTiered_sound_of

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

/- Executable prefix only; semantic proofs need the mathematical modules. -/

/- UNCOMPILED COMPOSITION.
Requires CertificateSeparable, CertificateBoundsFast, PacketLeafSemantics,
SeparableLeafSemantics and StepSemantics. Existing executable definitions and
Numeric4 are unchanged. -/

namespace FleetCertificate

/-- Try the inexpensive separable token cover, then the shorter checked
    sub-divisor dynamic program. -/
def leafOKTieredFast (composite : ℕ → Bool) (s : State) : Bool :=
  leafOKSeparable composite s || leafOKFast composite s

/-- Optional recursive evaluator. A proof may instead compose children and leaf
    certificates explicitly, avoiding unnecessary cap attempts at branch nodes. -/
def searchTieredFast (composite : ℕ → Bool) (fuel : ℕ) (s : State) : Bool :=
  close (leafOKTieredFast composite) (children composite) fuel s

end FleetCertificate
namespace FleetCertificate

def numeric5Leaf512 : State :=
  ⟨[127, 8191, 786431, 2031103, 536866807, 588775423, 2147477503,
    2147483647, 77294501887], 220, 77294501888⟩

/-- Actual no383 path [431,751,991,6143,8191,16381,131071].
    This leaf has a certified intrinsic separable obstruction in the research
    audit, so it exercises the checked DP fallback rather than only the easy tier. -/
def numeric5Exception128 : State :=
  ⟨[131071, 16381, 6143, 991, 751, 431, 127], 82, 131072⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem numeric5_separable_leaf512 :
    leafOKSeparable W20CompositeOracle.isComposite numeric5Leaf512 = true := by
  decide +kernel
#print axioms numeric5_separable_leaf512

/-- Reuse the kernel-checked first tier; no second expensive evaluation is needed. -/
theorem numeric5_tiered_leaf512 :
    leafOKTiered W20CompositeOracle.isComposite numeric5Leaf512 = true := by
  rw [leafOKTiered, numeric5_separable_leaf512]
  rfl
#print axioms numeric5_tiered_leaf512

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem numeric5_separable_exception :
    leafOKSeparable W20CompositeOracle.isComposite numeric5Exception128 = false := by
  decide +kernel
#print axioms numeric5_separable_exception

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem numeric5_fast_exception :
    leafOKFast W20CompositeOracle.isComposite numeric5Exception128 = true := by
  decide +kernel
#print axioms numeric5_fast_exception

/-- The exact no383 path [563,1151,1523] has four children (2251,3967,
    4603,6091), all terminal in the recorded search. This small entire subtree
    exercises branch enumeration, the disjunctive leaf test, and fuel recursion. -/
def numeric5Subtree : State := ⟨[1523, 1151, 563, 31], 38, 1524⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem numeric5_five_node_subtree :
    searchTieredFast W20CompositeOracle.isComposite 3 numeric5Subtree = true := by
  decide +kernel
#print axioms numeric5_five_node_subtree

end FleetCertificate
