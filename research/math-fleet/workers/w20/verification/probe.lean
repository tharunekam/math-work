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


namespace W20WindowFactorDispatch
private def seedAt (i : ℕ) : ℕ :=
  let k := i / 64
  let j := i % 64
  (if k<37 then (if k<18 then (if k<9 then (if k<4 then (if k<2 then (if k<1 then ((0x12903021200040e0402000209290800040509180107000008000c0f69051101150900060714051b311a180507040b050702090009040f004d3001ee06081800 : ℕ) >>> (8*j)) % 256 else ((0x22440800008183161d7000c2c1a13e131a1160c2800c08c030c1c8973200d07001038810f8401482cc080200300060061a06540ec3000282 : ℕ) >>> (7*j)) % 128) else (if k<3 then ((0x1050020f0480c2a02000083e3801800520d0002c12000380008000a8286a03150f81a02001bc002a0100c0a00016902a05041e034060c8ec0204078280e0e0081c2c04000480002 : ℕ) >>> (9*j)) % 512 else ((0x232820101485856201600123148e0030114282000008140800c0100c080828d16fc38054540a3360c9010000a8120346840c084060014083 : ℕ) >>> (7*j)) % 128)) else (if k<6 then (if k<5 then ((0xd0b439c108460d12505051204f842a4020b080008000a838d001820016140257e01284a41c0000214081080020e120000c01243832604012 : ℕ) >>> (7*j)) % 128 else ((0x12003032b000d052f0a12130713012b04120802340208051702000d122920361c0f04551c090b0a56060d0e1e33220f0b049d0a005522380003098d00070002 : ℕ) >>> (8*j)) % 256) else (if k<7 then ((0x2a0008004345020800500021cc06067c10f83b85021e1802d1d1030d001d10200002940618080261c306260c5860e2530100746962038282 : ℕ) >>> (7*j)) % 128 else (if k<8 then ((0xb13402090106c02680705c04020282418090a810001e080700400038080c070e8b00001020001400058202206010100210010040a0800001720309e64022e0202400241e2ac400e : ℕ) >>> (9*j)) % 512 else ((0xd08290a001413a61609100004010a0501022219070700171b180d062a0335021b170405010b1a0b084b170300040b030a1e020009081b01040a080e00091c09 : ℕ) >>> (8*j)) % 256)))) else (if k<13 then (if k<11 then (if k<10 then ((0x2100bc47c06000015000418060a3f25000e09051a07370308001a000b03000c0102011508010110004f0a040903230002020000430d00001138040a342b0403 : ℕ) >>> (8*j)) % 256 else ((0xbe60c12700149ca294e4104720b0d804200a0000805c4d420031032423137c602828814248e141085505027087181045 : ℕ) >>> (6*j)) % 64) else (if k<12 then ((0xc000064100c1491c73cf84834010d00108d0ac18105028f1ca009df700298016c0820403080070414b91441c544290a : ℕ) >>> (6*j)) % 64 else ((0x32d050c34192000e480863e20c0052c8088406001900001890045080120c5120c4c9913a18084021438314381001400180fa00e006624004 : ℕ) >>> (7*j)) % 128)) else (if k<15 then (if k<14 then ((0x41c3010c48105100003a9010d030c08000100d3070264f020c00180121c0890804412181c1a10e0258216000031c182004a3cb020202186 : ℕ) >>> (7*j)) % 128 else ((0x170613040000001808103c0b0b030703092510081100060a0000053e0101720805050804030d1100000c0d0001313002031000b0000f1b1c3905014106001409 : ℕ) >>> (8*j)) % 256) else (if k<16 then ((0x8126e1606946415080a0405210e400310210d000f1f0501000903080d0a050601052c04081100000105010003110702031d020a2a1f000b010909060b : ℕ) >>> (8*j)) % 256 else (if k<17 then ((0x28d0932a10151473d504705530b11000a08a0140442012850a51111c01067de1803c957405520901a59698e04a : ℕ) >>> (6*j)) % 64 else ((0x11000017020214060001790200039f08003804200b031c00070e0101060511000401040009000f0627090100044000000e0b1e08060201250032032a00070004 : ℕ) >>> (8*j)) % 256))))) else (if k<27 then (if k<22 then (if k<20 then (if k<19 then ((0x1400400006c0170078a0e3c2c3830624b11061c1a714009a01020011062c28200f04833a004ed4414d000040023012c0021804f01da54280 : ℕ) >>> (7*j)) % 128 else ((0x1c120c0345071100100d0202000123560002011001091011052b12012b0001000207020100001d20003d000d1f248101000200343c0035020704061c1002031d : ℕ) >>> (8*j)) % 256) else (if k<21 then ((0x30c0c05233908042e0e1402692e0204161e001001601c2a030112080b000b0c22060810491403010b0d0806040d0007113c020a0d171100051591130711010c : ℕ) >>> (8*j)) % 256 else ((0x6041a600444012aa49031e0810e32114351201953126009503504b610640a1085c082020009f00a450e04043000c1458002280000c484d6 : ℕ) >>> (7*j)) % 128)) else (if k<24 then (if k<23 then ((0x15030c016d3a200b000b570f07090900390500250b15040201070507021b0cb70800001a02030d12174302050c000201001700002000026a06000b202505060b : ℕ) >>> (8*j)) % 256 else ((0x2e1c082220801c06141850108c140f3425f1a48082080968029292010c0044c24680890605b0302680150e190821e12898203c2840c610d7 : ℕ) >>> (7*j)) % 128) else (if k<25 then ((0x202000a0200150b0200002e04171606020001dd020a00050c120cc90802050301052a0015010d200701000a0c00080002001d0201100907040d051308100e0b : ℕ) >>> (8*j)) % 256 else (if k<26 then ((0x218905121858d1230c8b020138200300800e9018e040838000100860861c871a009120400cdc067080602104833ce9d9712002112400281 : ℕ) >>> (7*j)) % 128 else ((0x20302072ea8200022c30b34001813420301a6043960a1429602121851c1c2e552344820e00000061010010e8084003840a1404f8e1e28f17 : ℕ) >>> (7*j)) % 128)))) else (if k<32 then (if k<29 then (if k<28 then ((0x50000060210000069040b1500000201050211030dd80617030f2814090010112202010b00021b000002110a00170e030a0903041211090404332203060201 : ℕ) >>> (8*j)) % 256 else ((0xa00a10640081c0a3b0381822360d80c0024010600c0401154041f0701806050f00400040387000010382c30001f0040204000140e61041a418060383000000e0300016038181e06 : ℕ) >>> (9*j)) % 512) else (if k<30 then ((0x180b1f090102000409050009010a1008012a0204060f06048127210d000003070d0318150b060500001502011919071f0c2210000216070f0300020003020e10 : ℕ) >>> (8*j)) % 256 else (if k<31 then ((0x2503070803041b051401ed1107151902000b0c0c1943011022000b09107d3d03010011020205060606130002150219040607006c030166050401050c08020801 : ℕ) >>> (8*j)) % 256 else ((0xc19060d0700040c2111061a0e010800090f0891000b0000300c000000060b01010403000c330b020c010a0e06080c1b27120202150138040208050100000239 : ℕ) >>> (8*j)) % 256))) else (if k<34 then (if k<33 then ((0x323c1020c28c810200a8040780000e10b840128d0836144800c0401402400262e007851a3e20e00002ce928430f185008100474973030f80 : ℕ) >>> (7*j)) % 128 else ((0x1e0d0207000c00011304020a0b0a08031511031185080a4902070e010000000121040700100f00060304030f5d0421000c17000a001000170700040704040301 : ℕ) >>> (8*j)) % 256) else (if k<35 then ((0x205402010100c3007335f800150003c0072010980a07048a00e0428808f20d01a48000a1d0000607050202a08048504001000240a0e36004040001808020e0701c8c000904c4806 : ℕ) >>> (9*j)) % 512 else (if k<36 then ((0xb14cb12010b0300020c192c01040203000e0701095d0445020901081c1b040800050006184a240714001f0c01180310010528031419d289090900c9021c130e : ℕ) >>> (8*j)) % 256 else ((0x4181062848d2e0684616384062a041880244882922c1123aa8a06042c000100521818247ac02643834ca421c84096079e180043048e9c : ℕ) >>> (7*j)) % 128)))))) else (if k<55 then (if k<46 then (if k<41 then (if k<39 then (if k<38 then ((0x4070901256c03060002020e0012020004478000014002020b0f00061708241502020d080f0d0e0c00110e060f07121812000001041702071b01011902030d00 : ℕ) >>> (8*j)) % 256 else ((0x80409f00142070e080040e2c184005420816a400e8b10100203839b12009802c701820807394185010d00000012b585931eb08390874c81 : ℕ) >>> (7*j)) % 128) else (if k<40 then ((0x200000004a7240123060608190225ca02140300000d01060500231d140b00030001060d04181a010a0000120b270a012e192406120304035303111010000007 : ℕ) >>> (8*j)) % 256 else ((0x284031a0401e02216110a000852801d0000042085e642800604080061500d0c8408a34bc00730c80f10a0058014144d70a18e001c47186 : ℕ) >>> (7*j)) % 128)) else (if k<43 then (if k<42 then ((0x280155e070280472210d814000a03808000f008001402010380409068142e01160221e011c010004c000207e3c0100c1618041400c04018301808010003206028180819160180603 : ℕ) >>> (9*j)) % 512 else ((0x10e000a0100010704144c040600000b050a000c0d000205230f000619008d01040009010004024500000702386101020d0104120c0005000103060101500e09 : ℕ) >>> (8*j)) % 256) else (if k<44 then ((0x84000301040200020c0a56030f0b04042220120d0a06030f0114006b07472f2e0105050a0d03000e04080711064028000b00001533140a010124380211254e00 : ℕ) >>> (8*j)) % 256 else (if k<45 then ((0x705001410030d00060000090e00010800002a0200000c1f00100008156b1f080104d302000f000e1c010a013c000901000a0507490205070300020f04020001 : ℕ) >>> (8*j)) % 256 else ((0x220c181120d1110008880020c3890c1ee81040405b000060a686411a2a7da020a342131c181b54230107041401608085000e0462e0440c80 : ℕ) >>> (7*j)) % 128)))) else (if k<50 then (if k<48 then (if k<47 then ((0x6901100c000300780a07380302200c083d01020e1b050a16010d0101110f00d8001b3f060b05030f010c0909030105000004021b000403220e1205160005060b : ℕ) >>> (8*j)) % 256 else ((0xd2010273010f07090a1a0406320304300576021f08000d0f13030d1c4900560e02072a0000081b0114021706110904080c0242100902026710070b0018130325 : ℕ) >>> (8*j)) % 256) else (if k<49 then ((0xe026c2235021f06280015051219320d3a1f0217010105001e0d0591052b111714280509002c4000040119050f1705010108001805180001ad1a013300000b01 : ℕ) >>> (8*j)) % 256 else ((0x9b010e1e0e0023010009050610040006070003011a6b03050a06160f2d07011f000206031049140500241f050e0009022103124d00000a07080908180702082b : ℕ) >>> (8*j)) % 256)) else (if k<52 then (if k<51 then ((0x401210d020300091534160106000e006d30020704000e0f04050301000907040b0d0115047b0009000702050b0224570f010f1103a3000300051d062a08042a : ℕ) >>> (8*j)) % 256 else ((0x85c7000002d20841880430432211c314b9843cb0053011cc20fc4054f34424200000b0c00060000b020e6161d301c001 : ℕ) >>> (6*j)) % 64) else (if k<53 then ((0x1302000800022a00000302020001050d0a0c0c01010b070602120c0504170101000111003b01070529042a001b19051004040302020f010d1f0d000000cf0004 : ℕ) >>> (8*j)) % 256 else (if k<54 then ((0x522ce000440388141470a2b2d28700109840c0808a3c007100078d8a320490006308830024a94004e5870c0421a1a1c0021e640171ed0795 : ℕ) >>> (7*j)) % 128 else ((0xc0400a300c08e18165085e182180811107202850b020421200642800e344cc2008592000cb80036008700041861e002861a245e10418501 : ℕ) >>> (7*j)) % 128))))) else (if k<64 then (if k<59 then (if k<57 then (if k<56 then ((0xa24184002cb290a00582041428c000c1853e9800a024809024144270834024005838a021d38a2024f9718388011a400ba9e740a43008200 : ℕ) >>> (7*j)) % 128 else ((0xc132501562e004503002a941907000802000a0111186e1308070024040001020e0003250c000c090e000105040708000d280430100c01010311115500001a : ℕ) >>> (8*j)) % 256) else (if k<58 then ((0x1400a1f1248406820c20c0c7438c14c42910a209180a2c30b12a0590703831002641810c183841e381840a3cc02022000716040161c1c200 : ℕ) >>> (7*j)) % 128 else ((0x4d8a20104111600e030a24c010000482023c0033e0000442002a60708148c2c0287023c0003214102201c203060c4090e104080000384 : ℕ) >>> (7*j)) % 128)) else (if k<61 then (if k<60 then ((0xd0d0009041300000000090005112c07070005150500001213240214047706070f300d0c00ae1617030d1507010112000a0303231e2621030502011b030104 : ℕ) >>> (8*j)) % 256 else ((0x5420003008c1831254f8b0c00a09361c11050021870e100061a481870055028065808440080010258296162010d02522839c061172e8c100 : ℕ) >>> (7*j)) % 128) else (if k<62 then ((0x180ac008800c750801830b8d010c889001f189036800106201930801e01045098008405061200086001590030000053a182050801ea2 : ℕ) >>> (7*j)) % 128 else (if k<63 then ((0x1c170a001604011182170c150205100200030401000514010b2300ce1b191315101000170c09070716001502080218020f160e19031e0c000403000319030301 : ℕ) >>> (8*j)) % 256 else ((0xa140d03071f0b4f100218000000020718000223050b150f05004100001b09c601000b00100402020202100b06045b131c030828230300090000052c01240a : ℕ) >>> (8*j)) % 256)))) else (if k<69 then (if k<66 then (if k<65 then ((0x380020f04200800070320064cc044424306000078300b410606965160c0c583040c2843c3019208a05051c0018804c07871a146a20a30106 : ℕ) >>> (7*j)) % 128 else ((0x54520d0800444120102014080000c220d0700022020c03400160b0d4ce05000030e0506800040e04001f00b000345e090010c0808010040809008280001008200018010280004 : ℕ) >>> (9*j)) % 512) else (if k<67 then ((0x10004000204040f00060708120f03120f1e140130000904450204010e8f050003e000010a032a6d2600101107271d0b3d000e0627000113080d0b002e340231 : ℕ) >>> (8*j)) % 256 else (if k<68 then ((0x14020021030e02160002000200000b0a17062407000c030301010527032c0b1f030616011100050000053011031611031a06340a064311030a88154904011045 : ℕ) >>> (8*j)) % 256 else ((0x204aac0c08081360c3010c102901a0c181044c019080011c0830e01c40070a3440718102c105043868102340170c1c18302647880418583 : ℕ) >>> (7*j)) % 128))) else (if k<71 then (if k<70 then ((0x4509021c22607382011e0c1002c00e18062d3050a20a0000000a7160c095263caa00408090008c40d02140809a140161a0d0811420088 : ℕ) >>> (7*j)) % 128 else ((0x420c1a0c020580020c2c0c0000000223042c98d04002990a3c002a2349100c9c3180600900603010012807820810480007020b0850023 : ℕ) >>> (7*j)) % 128) else (if k<72 then ((0xde5c31d1847f3332000098c0010330093842a9c28a1e05f00022c08d0a0031a282c10e1606104a41408b620878a180010a1920a8506bc340 : ℕ) >>> (7*j)) % 128 else (if k<73 then ((0x6689a63c488010e0019738042860020286120c28204200811c1c21e164ae807a04019028c3800c186014a3449104501b41a08d030420596 : ℕ) >>> (7*j)) % 128 else ((0x0 : ℕ) >>> (1*j)) % 2)))))))

private def indexAt (i : ℕ) : ℕ :=
  let k := i / 64
  let j := i % 64
  (if k<117 then (if k<58 then (if k<29 then (if k<14 then (if k<7 then (if k<3 then (if k<1 then ((0x40082401c0320101500109c08c0080900204c0202600c0a01b8060040e4020010020680100b0540580b00201c007ee8030080280e80a0040541480100209c0a801022050070050420580200404e0080080900403405003 : ℕ) >>> (11*j)) % 2048 else (if k<2 then ((0x40312c8130080040780301411c1d0070100300380a0060040b8130020740380201a0140600401408002012052090290090380240d813f2e0080080207a018010310120401480100209c0181202002c090020020102a839 : ℕ) >>> (11*j)) % 2048 else ((0x1800c0b807036074008350ad7bc0504b002018060050100040180200a0e00200900e0100180f004004018250121480100528205802023006150210050400780d04401a0e00680100602c008370020980782d00e12c0a803 : ℕ) >>> (11*j)) % 2048)) else (if k<5 then (if k<4 then ((0x80040109104003c0b3da03408c0a00c0fe028040310220140c80c00602c018110020040b807823b280901a03600c058020200081580200a0140883a00c02007804018120009ed0120d40580b0ee00c4b802006250072a5 : ℕ) >>> (11*j)) % 2048 else ((0xa0040780c003ba8040098200107480d00c0041a80202601015bde38603401073a7600c01167002008038750020080080500200c040010c20640c806b560a26e09801a0540300d01008bc30070020140080211216c0400a : ℕ) >>> (11*j)) % 2048) else (if k<6 then ((0x560141e81100200800802049c980101e00600800e040040980100200408c0300300205e6880209600806ba906c04c0c01d02001c0080502a0080805b06c0140780729c0280e801052004020151815f02100101a0201c041 : ℕ) >>> (11*j)) % 2048 else ((0x90080052da01500601001a00807800801906700200500300500304d62700500c07e01e00c00502100283e0040030040010090026830a733302b00452a00a01f01600102525405503e60b00f0b603600300201f04f0b600a02600e0150790b9 : ℕ) >>> (12*j)) % 4096))) else (if k<10 then (if k<8 then ((0x260080880100a00c1e0022842180280e08e3700500301abfc030450500200600212c0101584850036c1ddf0002004010020111bef88140aa010268ad0200e9b08141c02900500e04c238048040020400082f19c0186d802 : ℕ) >>> (11*j)) % 2048 else (if k<9 then ((0x202407f0100e0041e00205c00a760090260045407a01052c038900041dc0680200495400ce001e0242301001914001804022b840205e0060441500200e990028030021500180f0100d0060067063180500c0680040b8e8 : ℕ) >>> (11*j)) % 2048 else ((0xe0150062f100000002403e00200208100f6ad0280015bd00100e0058520020004430053a800200801500800700105f02a59301100303c00100507518c54f00a00366f00671600600700800d00200102e0010140030010430062ae008003001 : ℕ) >>> (12*j)) % 4096)) else (if k<12 then (if k<11 then ((0x1c00300200200300700200131b00115c84301b22a7d10ca2d800201900702100200500e00400116800200900400100400501900c00109b07f1b70050020010030690030035e702904c00b00100201103c00401601872801500007f00000e002 : ℕ) >>> (12*j)) % 4096 else ((0x40180780c07c00c0500100a0080100106e020692dd032004570030060f8008da004030078920360100209c0580f40501c02c0d8010030023e00f00100401c0d00500800c020090143d437c0a02c20e240100020881380e : ℕ) >>> (11*j)) % 2048) else (if k<13 then ((0x402c0180c00c064130029420048680c0cc12c0200105009c2e0170060046280203c0380049c0540381980301415405193edc005118090060040080100f2100100100203c0082cbfa0000305d0080040480a0c60149a005 : ℕ) >>> (11*j)) % 2048 else ((0x2253e600411e0030d701b00400800505b0cf5200f315300309000d2dd00700e00f05a00400200100100401400004400a00900900200803801601013b04600900676500700150d00200980701d0010173eb00103501100000a04400f04d037007 : ℕ) >>> (12*j)) % 4096)))) else (if k<21 then (if k<17 then (if k<15 then ((0x2c0010086be0170f304d0000030260000055d800d00000d0010090110250c000b00200100200711200400b0060070181460050050010050016d900100a0040030040028280100000060030281bb00151e55d00a00800900400000307e01a007 : ℕ) >>> (12*j)) % 4096 else (if k<16 then ((0x240c80580801001c099ab0056dc0280406a0040080200c0040100300203c01836006c940d81101200c0299500601c028020080300a10417a058010020300140091e29a18c010060071380092801d06dca84f00801167001 : ℕ) >>> (11*j)) % 2048 else ((0x40a40c803708fdc06068013a480e80288802c448014b200d9700100008816803003508000040080182380601e074119840008d022806006171830050040081dc9f01600c070170481100700404400c0080100a00416002 : ℕ) >>> (11*j)) % 2048)) else (if k<19 then (if k<18 then ((0xe014018971a52580f003002016c78050020dc068010240900784500a0100680a00634f5800300a0240100803034c010050582ec068010073e0128310060400403af5000000a830040100104520203410001fe601975806 : ℕ) >>> (11*j)) % 2048 else ((0x60140090fe00466083900205604d20e0001150027700011b000459f1a400c00300100801c07f00502102d09505a00201801e0eb2e10750003b700109c01800302500300d37a0071ab00174f0130490011990080003a2000004005052342016 : ℕ) >>> (12*j)) % 4096) else (if k<20 then ((0x17a0441980405c0080103d0000100704cb0a000038580e342001fea086008d1803c420159187e02a22c1007a00538ca8870226004008020020000000c04400405809004014fe800002801408090040f54dade00600d74025 : ℕ) >>> (11*j)) % 2048 else ((0x11a0481e80307c04425804bdc0600185838c0281481a1f81d0009e000a0048d0ce00201814002326168010020040ac008180020190283006c01001004488024280050021a4028020020100c8400040180181c351dc40680c : ℕ) >>> (11*j)) % 2048))) else (if k<25 then (if k<23 then (if k<22 then ((0x2204a8001058005958b100a0d80181a04401001713b3871c010050040040480108c1241200200204c0986723601400e64ba600001005020020030970020080290c10200ad200200608cae80431a104018a700c02000e5f : ℕ) >>> (11*j)) % 2048 else ((0x4a00100100102100f00909a32900202f00001100083700700000d00203702400a03c00179000d6a10036bc00a00100600202b01000402603600600100700e00200800603f0170170050010051380010003fb51b00106906611901900f0015a8 : ℕ) >>> (12*j)) % 4096) else (if k<24 then ((0x2001800810004b20001020140040d00504e1c0008020123880100230e00c10858010004028020020e800004006068e000d027c6c019620083fc3080206a0080284f03c01408801061ba0018051d400c0100100207048001 : ℕ) >>> (11*j)) % 2048 else ((0x1201c1180502e14c604430040241b0000001300200c556054010003bc00402d1911a0aeb880c0020100000141000003013003c74018020060280080200a0040501e98e008020000840382182200a01801805cc4007f72fe : ℕ) >>> (11*j)) % 2048)) else (if k<27 then (if k<26 then ((0x22282d81f001809ad0000101ac0180315aa4401146000004068cc2a60280180300a0040100300200925863270028157b51620154591300800409816094034008176ce028090be17402c019de00c014298080880540c007 : ℕ) >>> (11*j)) % 2048 else ((0x35600702000100500205a00400500000400100600032103800019b3d600200709e00100100300001278f0020720001ba00144c07603500d0120000050040150045e502300500100200276b34c00500700803900000c00503d00c01c00285b00a : ℕ) >>> (12*j)) % 4096) else (if k<28 then ((0xc0b8d70020040010e06a078008031e401403003000000000520021b3e6801000002c100c004000058160bc019dd802000004010051a87842502300c03800000e760040231775a00c00b810162280514a001efc14016 : ℕ) >>> (11*j)) % 2048 else ((0x612e20028010020127e80600e07c018020ca00402800b8c006ea8000160040500600003c000040520010945400600c008000020040d0030c80184a00c00601003812016dbc0585c023f1c020010920080101d00001a74803 : ℕ) >>> (11*j)) % 2048))))) else (if k<43 then (if k<36 then (if k<32 then (if k<30 then ((0x203b98aa000000c0700100802c0000904801440d4801c004327d55fc0801b00800e0300d802f2800400d4a0487dc0080500605fe980b85a0140001200a0040700f0080180d80a00072c06826152357e800003c0200f802 : ℕ) >>> (11*j)) % 2048 else (if k<31 then ((0x60805b00e00e010008170500a0010010060b00607200c01470806bf0048138d00060100b14900201f9b8710a37b46380301800a3d80200c002190a10000380400c01c155d654bdb00180782e016008014910b209401871 : ℕ) >>> (11*j)) % 2048 else ((0x33c01800805c200081d803028dc00182a0141372b033c260e40c0024cc0300b0434cc13c0f8011fc068030020109c00480402c03c0b00c03401014a4c0120080900400a004470036f00176182203400401800c5a0041f87a : ℕ) >>> (11*j)) % 2048)) else (if k<34 then (if k<33 then ((0x14197150050040400100000c0080080203000c0080303e0040500000200592001079fbc48801bac0e40080374835c21067016070088ef0040101200103a02c0232d032009244850021c8018080b801c0480102400423017 : ℕ) >>> (11*j)) % 2048 else ((0x2e0080081000802c02827004928088241bc0800300f0060042d80402210c220000044240257c02a8bc00805aeacd0a5005024dd0010230022457e005000384008090ae018018f67288780081b0008cc0203a3220d002001 : ℕ) >>> (11*j)) % 2048) else (if k<35 then ((0x1103a00800100200200100400515100600204803200900417d02a00707600201000700404400639204584d00300b0035c700a00710e0036d601507b0040045100050aa0910050060af00a1ce00001400a0200280090af0f000359a00200a005 : ℕ) >>> (12*j)) % 4096 else ((0x1e001c628018fe0283d0050640b1ed8020280040000d0121840001b018a003300100ab38008000041a8098156b00000101402e00c3f1400080180100bdbe0145c41d96a00c6a80b0cc0b014003e7c2780202b05e028033bf : ℕ) >>> (11*j)) % 2048))) else (if k<39 then (if k<37 then ((0xa01c0687800403c080060200300780700400591001008594008cb022c680100100a4940200104a000288157fb648f591e033f0804039010009c58fd1240080400301f5713000bd22aa81c80f000ffc0300002a0f002845 : ℕ) >>> (11*j)) % 2048 else (if k<38 then ((0x22d0ac00076800300d0030040440030010381d301405c00f17200201900903f00008600403d05400202f00c0d00131f300100509d05281a00d1fa00800301b16903700246001200600200848e03301b0040000072d500900b0d100300d01e000 : ℕ) >>> (12*j)) % 4096 else ((0x60a00e00700100800180506500164e00081813200400900000600402c00000301b8190e956a0030000000002da00300000001700000001330e02d00414615800003d01d7ab0020400010032ec02b0bf54901e00600100025c00404f01300c054 : ℕ) >>> (12*j)) % 4096)) else (if k<41 then (if k<40 then ((0xa0f50060070020080392e00040150192c708004f0060070223f708400500003359800201e00200c7cb00200301200b8351440150040065a281700100004300e0390010a002201600300100012f08d00100000406501a22400e034649006032 : ℕ) >>> (12*j)) % 4096 else ((0x4ac00402003a6400c3da6a0023c00605602e15c028040020380800403800402004014014018020a4004a200b00805afd80200209002001dea1c00080309a06c08000004040008000100000080000403c0c01900031000002 : ℕ) >>> (11*j)) % 2048) else (if k<42 then ((0x4010110030660201c80100a0200180203e004008020022e0aa8010060287e81800ab64010020040081080405213c0480413314c008030020179e001010380080050c00284d8b3044060148090284640100201803980813 : ℕ) >>> (11*j)) % 2048 else ((0x10010080090030020030030010010000071a400500b0bb00814e00500100643601c0010058260fb03500500100f01100100410b08200700400200800402900166302f00100600413a01b00700900900203400119300e09300401a5aa142004 : ℕ) >>> (12*j)) % 4096)))) else (if k<50 then (if k<46 then (if k<44 then ((0x3a074058300063ac0980001c060050050140101380201801898805018018018030099f00781402c029e100900208c168030000500100e0040041300700e0100b802002040b15dd0c005d63b193b40040700182c00401806 : ℕ) >>> (11*j)) % 2048 else (if k<45 then ((0x202200000300100700244d00000001f01900c3a90040200010040f706100000400058900d0000010040181b600800700000003201380b62901704600100105c0070010040250628271a500e00100900000900102100b0060660482a304b000 : ℕ) >>> (12*j)) % 4096 else ((0x78026840b01002000054cc04004010751d00001040010000d0a80da7801013fa000a43c40e01c0a28801010070185f01c0014803004040000207c0f0102a054030009e010a600a1b048000016805406 : ℕ) >>> (10*j)) % 1024)) else (if k<48 then (if k<47 then ((0x2e0101f0082f80441100400400c3c007020018007780000040300b00201c0900103a0000100400005802016018028028010081000281d04a0080f809038454000030020244e002002004278020000cb3680101c01b0301e : ℕ) >>> (11*j)) % 2048 else ((0xa7c0f48880502403407a950020040080302c0000082d0ba0100177a0020000200223ae966d80501e1ac050020141940500227ca321e802714004108010060080b803005df42f1839f2c600b8020077ca1a80000202002002 : ℕ) >>> (11*j)) % 2048) else (if k<49 then ((0xb40a05c0500b9e0682801c010f80000400020050078d000be0100001c270084e01000214042880000c1b0040205006004070040100c1a00c040016d00c040004366806a184900809a994f0040321c01 : ℕ) >>> (10*j)) % 1024 else ((0x2485c0040030000010010050000060020040020012a903a20a00501c0070330080000000000010390030022cd00284701300100214700200008600300100700c0f500000000000a05900183f01872f1d900200b00300118f001009004001810 : ℕ) >>> (12*j)) % 4096))) else (if k<54 then (if k<52 then (if k<51 then ((0xa2de0a25d40020022c40030080033c700a05700800800300466174900204700107c0015b100200101d00300300301100027600f41200000034500702148a01500101a01204500200200885a003008003037001000004000026002007008001 : ℕ) >>> (12*j)) % 4096 else ((0x300589802c00800004bd40041bd6703000f2c80113601a7381801a00042809002000010120ae0040400003c5451c05d00805c150b602c00401007cac0e004007248070020001be0f137026022004090ef00000001005 : ℕ) >>> (11*j)) % 2048) else (if k<53 then ((0x4df6400000010074de05d0010010010040000000060095e200008900000000300106806804000101202d00700200700900500782a00200900001300100003200200d00100068a3d140f0000000050010370036cd2d71b6005009003003002029 : ℕ) >>> (12*j)) % 4096 else ((0x902d00103c00100000204000000b00384800000400200704301253702d38d0060500020020b000500000600000f0005010015f70000000510080010000010316f000300300100805f00200200000a1bf05701200100500d68717b0ab1cf00b : ℕ) >>> (12*j)) % 4096)) else (if k<56 then (if k<55 then ((0x8a9c93006000058108030dc01800003af202c0780400c0004d009006001ba80a1ba270010070000140100000c04000806008007a343c01001400000008494008c70040ec020000020246f00114a0080180a00a027ba8bb : ℕ) >>> (11*j)) % 2048 else ((0x120037c00501e005787140341700580500a0040100a0020001a802010010010010080040280201803f7180d0580240d004032ec00d01fd32003f100000e02c02806003edc0200400c2203c80000600c0000800800c02042 : ℕ) >>> (11*j)) % 2048) else (if k<57 then ((0x4003ff0240080000080d00820c008050040dc0000a0000008080001200c0180b000fb3ee3f7df202038008046384278100092883b8160360040d00602625800005012028016d7012010776ce00400410800014040160d7 : ℕ) >>> (11*j)) % 2048 else ((0x60a8010002d400c0355a11e00742823d121500300101206b140000b09d80080100c016611b90000182600000c0181103772208c018133961a002045000b30006c804c0022200a846024000000187c58580401202805800 : ℕ) >>> (11*j)) % 2048)))))) else (if k<87 then (if k<72 then (if k<65 then (if k<61 then (if k<59 then ((0x600500001400800000101000000100501a00012a00000c7d707b00100000c22c0020fa17900500800c00146500405700303201900126d00100322f00800000081e00000303400000800e00500000642f00346e0650073e00622d9064006007 : ℕ) >>> (12*j)) % 4096 else (if k<60 then ((0xa00000300c0a800c0084b062cf400f9c01400f0e00200400800000024048000070a00140000000283096e0506e0051f01d00e05928800202014011040000043200000c054020da000008040110400026b80d317f6404808 : ℕ) >>> (11*j)) % 2048 else ((0x251800300100000102b00505f00b00a03c00b00366800700500444b85923a6721b812b00400201701900501d00800300060903850200318118900003667d00300900f03b5170010010030050004eb00000e01500e06700200d0000010f100b : ℕ) >>> (12*j)) % 4096)) else (if k<63 then (if k<62 then ((0xf00a0010ac00101c01200300701f0030060030060030020036070050f500400401301e00300d0740350070fc00503a42828d00109200400900300905300a00f00100002600501500553a03900600200400e001034001008055001130001823 : ℕ) >>> (12*j)) % 4096 else ((0x6004008024080d46280100a094070d00440100100700416805001008010128220320340700200262c070010d606809004f8600362bd002007a6c8020021b12300096e0383900102e18c154c000c77c03808074005f7029 : ℕ) >>> (11*j)) % 2048) else (if k<64 then ((0xba0008018021720380500400a1840180b00a1b40b0210061faa803c0147a43754568600c010010000100184800a00401038002a4ca4c0b002204040454120804e80501e3ae988120220100081c0060086900c010008079e8 : ℕ) >>> (11*j)) % 2048 else ((0x91980020051a107a0750060000000251530010010010030f86b10060042f300303c00700101400600000201200201101f0020ea03102000100026b11f0000020250040ec00406c02d00701600704d00100152b816007001004003004006000 : ℕ) >>> (12*j)) % 4096))) else (if k<68 then (if k<66 then ((0x2061350081be008018020020041971f00200c0000400c3480880201000804000002005f100b00401c0200a0260106f8300360080e8244620040180329a00fa18000220881c80adb60080080ec300c42e8030041b402003 : ℕ) >>> (11*j)) % 2048 else (if k<67 then ((0x101703600e00800084600000400f02c00900066b0002450010070006e965005900100f00401f00107d22d0030000037e10010231890ba0040210240b045c00200105100e01200102025f06c0a066c00164601700100500200000a015013004 : ℕ) >>> (12*j)) % 4096 else ((0x70030040000fe00014a00003e0050000063a60000030d63c600000005b0000b900a0476da0090020d400000500100b7063e70000072e40000030030024a000206f00183d00d00d06401e04e05500309d0300591ad00207802500a5ad002004 : ℕ) >>> (12*j)) % 4096)) else (if k<70 then (if k<69 then ((0x3f100108f0da69000d84e0040412fb00700200100d0d605000500407407f01800100100100703a03501100300000a00d00100000003000100f0030010023b175d00000d00800200200067700101f69d0043e300800501501c00104a17a031007 : ℕ) >>> (12*j)) % 4096 else ((0x500000c0067151430020000000000104520020040064d400402a00080142100500c00c00200001100d6950020010040010050090110002ef01300300000100500200a00300a00400d01a00300900105500633f17c02900000300306e024002 : ℕ) >>> (12*j)) % 4096) else (if k<71 then ((0x1404817002350008000040340800402600735b778070041180110a000a080185400c02c00800af637283802002004217f00082b80000225c0400bf4700402400802f401341b898001a940085d0001f8000212521380001f : ℕ) >>> (11*j)) % 2048 else ((0x60130010050055ce00000400286000311800303944300700100100000500100000000a00410904b00000501a7040000080070010f800800500001018b10500f03306f0000030010003460140000000020027f7185000007001002012000019 : ℕ) >>> (12*j)) % 4096)))) else (if k<79 then (if k<75 then (if k<73 then ((0x847c0485800c008010320035ac008026c40680200600161e0f80a4ba088020194dc03819d690009000700d09600000800006004030050000093a8360100100000200402c0058003a0180301100611ab9b646d400567802 : ℕ) >>> (11*j)) % 2048 else (if k<74 then ((0x40b4000d3005b0001ad8000eac0080f01600c190b12ac0280100700200400004307d3002816002158008030040089c80101400400804d520141880100c0a4028060000c42300300c2200080c0021d8198d10339d816956 : ℕ) >>> (11*j)) % 2048 else ((0xc000003f9000890132b491c00c0b07db7400b093cdefc0000027a02a00c01003000017fd6800000640001b004009e4805000fc00200100a0100c80509e000078160020a6148010020742200d0060040380a0040d404001 : ℕ) >>> (11*j)) % 2048)) else (if k<77 then (if k<76 then ((0x2812001a5b0000140f5da01e004018000043fc008020000000905641002282e33014f5c109c500000f8000700a0a8af036011d48800020223701a01f0021e41e80700400c0381b0040001c800069978018300bb27800000 : ℕ) >>> (11*j)) % 2048 else ((0xc058fa0af12a05404c4d04fcb81f8030020404ece801007401003016f1c0a00300c2ac1b00e0c00bc008930000280000a00c000009ec001c640180203809c0084e0be0080600500001c0b00400400024805075d15b01d8 : ℕ) >>> (11*j)) % 2048) else (if k<78 then ((0x903300616702900000011d00272c00000584b6d30115780100000680f100c0000090000030140060100030000000162bf00010c00000104000000a00045800100101f02e00100100000078702a00239300015c00008e01400100000214600b : ℕ) >>> (12*j)) % 4096 else ((0x2c0030000120200d21b400700300500100600100001100003a0130220e700402a7af00200000100001352101100000100101300200a00800208e00000050000433e00800200483000101e00001104f00300406800000100300400100458a015 : ℕ) >>> (12*j)) % 4096))) else (if k<83 then (if k<81 then (if k<80 then ((0xc2074127a1003ed183801002004228089b0078bf83500a0007200b0000000480c0240e40db2a00e00c0f4920040080600e0420040181632000c0b00000e014010070043479b0060020165c00301a0fc0100000202401888 : ℕ) >>> (11*j)) % 2048 else ((0x6e16407002e88010008070880080000c20e0000000c000007bb80101e02c008002c20a800000000c080132f000010108020000041580d14a04c1a57d6780180b27d02205c1d04900a0280080326a0c40680800007400800 : ℕ) >>> (11*j)) % 2048) else (if k<82 then ((0x80052800501208007820004022608420020240080300022fec003022038068220100051a2a795a2400b0640800440d80200604c012926d21300196e02400c0158e10200403a1c002008010000260301a87201408402003 : ℕ) >>> (11*j)) % 2048 else ((0xf20340000b00cb6d1591c00a038008012568340589b0000006d0000000327800100a0c80180107e007e50020013500000b324014008027aa05002004002018008080020d80100e0020100100300a390007a304a01008825 : ℕ) >>> (11*j)) % 2048)) else (if k<85 then (if k<84 then ((0x2600100200003563401a03a00300101d01d0063f600200006900700101027100002509c1370550020060010482b70010150160a111a00300000101100600400100800100001a0000322f900139f00424f00000000400e001004000000840005 : ℕ) >>> (12*j)) % 4096 else ((0x3700800502b72d59e0040dd84200300d00000b00014000000601b00405700700e0011ac6bd00200016b00000200110855b00302d01800507212000e00056e00200401500701501a01502f02f00700108612d1660560bd00921d0a2003004006 : ℕ) >>> (12*j)) % 4096) else (if k<86 then ((0x200aa20016ba0004db7c26c0937085d02c0140900945d3341080f8fc5fc0000300c020008016e40080300100000c0100203e0080500202604c0180825600c0307c040c264e8038f4010188000020000e81699875c00023 : ℕ) >>> (11*j)) % 2048 else ((0x298df40392803c00c028000120640183300a0004580201e10405801ade0640000119c0300013809a027f000e0042c80881000005c1002e38400402802032018007e601213406d6c022094020052820080081504c2080504e : ℕ) >>> (11*j)) % 2048))))) else (if k<102 then (if k<94 then (if k<90 then (if k<88 then ((0x7603f00000400b00000b0146fb00349a0003d407204e00000700e04600200700500b15407f00200b55100200400600c0152d500d0020030030040000010380000a204982200800100400000915f02d64400907300e15c0010020000030043d1 : ℕ) >>> (12*j)) % 4096 else (if k<89 then ((0x184a40600001001400861de4000028008580008480aa5c07803807006011fa80000881c0180600e17c0000d0780080b000000673cd1c8000030006d00080040180591f1a40501901c0600180101801006802b6c0080258c : ℕ) >>> (11*j)) % 2048 else ((0x1521040800100000400f00a00300b00204a0020030050140020ee45b09300300f0210030190ac00315f0010031cb0f208800d04835e00400640000057e0020231560110028340004190002bd00400300e40d008057002201001001004002000 : ℕ) >>> (12*j)) % 4096)) else (if k<92 then (if k<91 then ((0x5200000b1350681480086500bc48028040060080f0000560041300006414804021008004038000100084901c0050dc0680004f12401b2001e00013a9600200000803000064028000020000082900ffa40800a00201401026 : ℕ) >>> (11*j)) % 2048 else ((0x472111150c200a00200600200400100400100605701f0190010190140010131640130d500700200600401714600a00300800401000106e00300600101000402b0110558030070011e70545110567b00020012f60021c500100a000016287469 : ℕ) >>> (12*j)) % 4096) else (if k<93 then ((0x60040480f1aa008010a80020080101bb780040080403807c01802037554030af0020143204d29c2dc0204900a0140a9150141b402aca0520112b054024384008010040140a0db0080f40d803be80ec01803004087a9861 : ℕ) >>> (11*j)) % 2048 else ((0x120100220c01c0080000500201407803000004089090000160c4e50001e8000010008f40980a46a1c45b71cdb80040257200c0180000e0020029101d04401003808195f240006f05c00e92003000028e909b01c0200402b : ℕ) >>> (11*j)) % 2048))) else (if k<98 then (if k<96 then (if k<95 then ((0x220040080121446c0000f001ae16086145e0245780f0035dc0183f0100140100b0062380288101607001002002000041e10240200a00d11a00403a4900202401801086ecc010110140082d0031ea2980232203409801080 : ℕ) >>> (11*j)) % 2048 else ((0x120001280306a0301a0000117340182900a0200780100e09c060050007f04880800824c072da9f80040780108c0040148830000c1a815010247570000060140700002d59aaa00144e03c5e0011140340001bcd203002802 : ℕ) >>> (11*j)) % 2048) else (if k<97 then ((0x8001f4036003440010026280002f372000000000000b006039000038008020008c80280704556402000096008000000060000009a11200800800016008065df00a0480100bce20f4068030021040100801000981007 : ℕ) >>> (11*j)) % 2048 else ((0xd900d00000300000200101500200000000342b0023d300d00100d55200800300319f00000200700311f3d400583b00b5411bf0580640180020ce02600100201d00000203c0050180130010006420013ce01515b00e0b800270d56500101f006 : ℕ) >>> (12*j)) % 4096)) else (if k<100 then (if k<99 then ((0x16008018283d204c2300100c1340600375e0880002b0004040500001e6c86582300204cd501700000c0100500c03000cae01be4c02cf4038004010010400000703801e0200a00a0060075a000232058018010040e400001 : ℕ) >>> (11*j)) % 2048 else ((0x2eefaca021024844de8240240107b80335600000803004040050020140a80000201400c0b8010680040001700000add82d00a00400005f5401d5900b0020540100102003c0603f0002f0008030000d80280200094800024 : ℕ) >>> (11*j)) % 2048) else (if k<101 then ((0x7180483100a5cc2e803a0c008586d1000f031b82000008c15003000008040610040103880800000803800026008068030fc01c0a841006004018990022f2aa00814a2380000001403c010010020180100204601442835 : ℕ) >>> (11*j)) % 2048 else ((0x7e000046850012052368a40080000180000000c0400b00801806aed0000101880004400800000236058618a331c000a980100008410214000000830006ec1e000006ede0218001f046024088250029340049900200008002 : ℕ) >>> (11*j)) % 2048)))) else (if k<109 then (if k<105 then (if k<103 then ((0x402a00a0011c400000c00300300027700401700c00006d00b0020097f40091db0000090030240000050030040032c40bf00000735f21a00102301402100180d0070000310570000000040020010020090fa001002000000028001027002004 : ℕ) >>> (12*j)) % 4096 else (if k<104 then ((0x702562c0040040030e800500002d01d0170001f200000200305500d00300020f63602a1130000000225ca00700e00500100d00b23a00200308c2f406710b00050c81200b16a2320b501401c33b00800115c2a10050200070002d622861a051 : ℕ) >>> (12*j)) % 4096 else ((0x224019aa00800c00005004000008072da0017c00b01a574028000000fae782700400c000010040100080b02202402000000008020020021740180256e018058020060280080300203c0084e08109009803019054b6802 : ℕ) >>> (11*j)) % 2048)) else (if k<107 then (if k<106 then ((0x401c011540000ac0100304e010b21f70040000300005e0bc0000300003001853b7200c0a6c90821840207d002b480550309c09c029270018980001d00800c09827004010017b30099d40780001c00000030b4600400806 : ℕ) >>> (11*j)) % 2048 else ((0x40000018041ca0a00080400001c0380000000402004f7000400000001d98000010220d40000d022000159e300428c0080100a003a580de1d6b80034800a008220040020180206b0c0000978010a2000000000660cf0c804 : ℕ) >>> (11*j)) % 2048) else (if k<108 then ((0x2000da6847004010400010360100303601e00c018360080100800100a00402d2900201800811dba0f8060081d003001623f1b22c050080020000000d0060b006f640120080480400e0140023f0020142c0000006d40080e : ℕ) >>> (11*j)) % 2048 else ((0x160080c8060500000000c00c0646000001e0d4008390033bc02ffb0040040d826008008040440051dc0318f0140ac00820010004418030220281080204c0483402e09c008040020120500b80668828400806060d5c00dc9 : ℕ) >>> (11*j)) % 2048))) else (if k<113 then (if k<111 then (if k<110 then ((0x200400400000319e00000600202f00a00100900422800400300000402f00a01382f00678300339082900341e00500255f02a0020090020004bc00003900001a00600911a0fb4f700e02800639700102600000501800100c03400100200f237 : ℕ) >>> (12*j)) % 4096 else ((0x40000400800201813003000002e887a00a00670811001f38110060000400f005089f501f82e10be743f001010000000030172b00325041600c0a80102c1240215e022000080020021640980aeb00000180200b3982108f : ℕ) >>> (11*j)) % 2048) else (if k<112 then ((0x4281205500301e2e0018f1002038000050341a00100400001a2069f73a0001580003601413800ec400c000000fa3d00007a00e030140036600080189638e0539500400057c0101a00a3a0040000020b8003cd00a1a848007 : ℕ) >>> (11*j)) % 2048 else ((0x498c008000020401a0060020080000100804c000d87220bc46803002000000930001880083100009c098082200044bcf2004020110007b20001d0060000cc0580410604803806c4a018000040060ac0481c0160340681e : ℕ) >>> (11*j)) % 2048)) else (if k<115 then (if k<114 then ((0x2000048010000140080c0060081480a007bacf5a2000601c000002c80200180513a0081b001000124070200120c8090150040a40e00002001a00802000004088154960100162b0120500300506c0000100100800001003 : ℕ) >>> (11*j)) % 2048 else ((0x69b0002207b652a0060060000cb00500000500000017002800038700102004a00000000600001700429800500600e0050020140030080050013096b785d0080560010000050000e200100001b0b835000756835400231300700214c368005045 : ℕ) >>> (12*j)) % 4096) else (if k<116 then ((0x120240300201e00406ace00400001f2305801402000000004c480101600c0104600a03ecb4d5002000018020ae0500100400600029800016015968410060280000100002c0d07202e1e40000000201c005bf0000082681e : ℕ) >>> (11*j)) % 2048 else ((0x200c018102aec101281710400175020002024038000080147b8030000000012966d8c06800000005002037011b8801800000014000040030200c00003401401b3700800c00eb2000000000014ce0000801631200000803 : ℕ) >>> (11*j)) % 2048))))))) else (if k<176 then (if k<146 then (if k<131 then (if k<124 then (if k<120 then (if k<118 then ((0xe03c79630a0020012ed2ff00011d0074c303a00a00500300000700800907240c0035be0020cc00203300000183a00400001a19b0150020010090000010010015270190022ef00302248100000104d48d00000900317100000e0011b9632003 : ℕ) >>> (12*j)) % 4096 else (if k<119 then ((0xa2600837398180004098020320100000d0160ac006ba0460300004c0081b00602600002c0880333800800000064014608035380100304e016000020bc0032f8038000300001780103c028000020160080114501e021a000a : ℕ) >>> (11*j)) % 2048 else ((0x263c0800000000c0008216e00011803000000018110440140302f00200401b5c05e01c0285f01402c0019800000000b1e00c2fc0100bae8020038050fc194000ad0460042b00400624800cf50200302182b002000484d0 : ℕ) >>> (11*j)) % 2048)) else (if k<122 then (if k<121 then ((0x1401e9401c0000a0008091e40000d80b0100039000b410db0000020000100480500089815801050d040580300604c010000001bc010110b600c0c8060081000063b8aa0cc3a02a002002038010000000182200490804018 : ℕ) >>> (11*j)) % 2048 else ((0x1cca0022ac0080000603801001026004100020220080280004206c008107940328a00900201babea80ad34c0f80200605800af00002f00d807020048078010100280682a8a071c028000360084369c0240a005001 : ℕ) >>> (11*j)) % 2048) else (if k<123 then ((0x200002e0020002a46ff00001f00302400700a75000202300100302e0350080016a20040020010d800600400416e3d20020050d100c00300303a00201b78e07f3ae27200b0020b800270900400200b0020070bf00a02700b00284a00106c004 : ℕ) >>> (12*j)) % 4096 else ((0x5ad8c5968100000c008040e61108800101400814805dd0044038401f00000305c00a012c180d0040200300356a00cae8040140406280c000018f680400a020020012080200107f004000928010000040480147800400013 : ℕ) >>> (11*j)) % 2048))) else (if k<127 then (if k<125 then ((0x14014450c800002c000830203141d0010003c48681a0057140002800c0580378400463c038020020180b00103000001801006020008100481000f94f0fc005def800024a88f8010540000180a00a020e50a62042c002822 : ℕ) >>> (11*j)) % 2048 else (if k<126 then ((0x660020180150040ab72705800002800300227c00500027e00201205d3960060000320150630040de00300000a00285401200100500400200500500000200200a00a0010340080020130030d90041f91230030142811df003004016015003003 : ℕ) >>> (12*j)) % 4096 else ((0x61c900c00f07e00900f1e40190040000c600200002906600400200404000700b14200f0010020010b101200300901f0080010010010010200684640040040010060013ce01d82100300401500544701c26900100d00003b00437b0020ed000 : ℕ) >>> (12*j)) % 4096)) else (if k<129 then (if k<128 then ((0x32487bd18000100000102b00100200a00103200f05a01036b00c0000080060a485000e5c20030032bc00000011400279200300100200200000d00513702900c04605702155700050401700200400700000000200102c0030037345f3010021 : ℕ) >>> (12*j)) % 4096 else ((0xe600000780100a0dc0118c1d80100481563a0bc0000000006a7d800bc3454000060020080000116c0080000700607801210b9a010020050c18000505b01603c008020080001100e6ee0080487e0040001380200a00000001 : ℕ) >>> (11*j)) % 2048) else (if k<130 then ((0x88808c62806c82020070260060100380aebc05408002006064038010000383600758c0000b0010000080180b000040030014bc02c018010080004900b001bdc0bdb300401d288042821200000500a048018f90080380800e : ℕ) >>> (11*j)) % 2048 else ((0x203b00000100047c00100300043a0dd0e200400500500100500000f3730010090060026b521c00800000301b00300001000700026800e00401833a01000600201f01102700200001e84f0000023e800000c00e005008000000014056000001 : ℕ) >>> (12*j)) % 4096)))) else (if k<138 then (if k<134 then (if k<132 then ((0x3692780001af00100500100200d00802b0004a600d0076ed00100000000100205329f2cb00e00001163d00200100100000000b0161fa0f63fc2ad00a86205501800500600619f00810e0245af3d900134201b00000100200c0022aa1d8002001 : ℕ) >>> (12*j)) % 4096 else (if k<133 then ((0xc0a02c010280114c053480100802010030142005835074073fc0e34475028060080100c2903c2000814250190402700c050943301c10384bb652cd1681c00407044070040207002f851e0040b0040b : ℕ) >>> (10*j)) % 1024 else ((0x100080a01200501085601b03f00309b00228700001c57a00383600101e71000400f58400600504718900200000b06b00500b01a0020010060070020040010a704303510400600412a00c00d00900204a00a00100c01305801d0153cb0c3004 : ℕ) >>> (12*j)) % 4096)) else (if k<136 then (if k<135 then ((0x42008010014220100181757d1cc0000101200403915042000e10030120177d00900a018198011400740480c002004020114d80040000063a030b600c00800443ba10ea004730000040080080700001c6681400400c42004 : ℕ) >>> (11*j)) % 2048 else ((0x26aa00db510000000f2f500c0068b0000000540567351e2cc0081b004008fc001d040081700000401800802e2e0003588001600a6580c00622c7901a00003801b0f01513c0181700402a6c8120dc0cc0213207a00405801 : ℕ) >>> (11*j)) % 2048) else (if k<137 then ((0x246637400000066a00100000000007705803528e85e00000000100601203805a00a0040400006012a64ce00b00104400b00000101b0100030001a109d6030b700e00100103200100349000000328500302b0000040010050d2070008001005 : ℕ) >>> (12*j)) % 4096 else ((0x10030000020505310665d200800311900400400700803400200c11d2a30010210020130730014af1180e609400100c00300600f1ca00f00300300701b00103300100201762f00b26600502000207a81c00304d0051f400100200a0d9 : ℕ) >>> (12*j)) % 4096))) else (if k<142 then (if k<140 then (if k<139 then ((0xf642480000501c15a478260000d8010030001dab09dc00202c1d8010002b48582302a0140380f00800af300200229802a64002ca83dd81000000468044083500f000070004021a2c9e1e4010630080f4020a6001db00b004 : ℕ) >>> (11*j)) % 2048 else ((0x14f63805004000007ba0022736101e24a002c800703e018003460043d00000a01600004058d88010008003cc0000483103c5e82319d00484401800d8203e43dcc042014010006800000400006805410093a4c0140080a : ℕ) >>> (11*j)) % 2048) else (if k<141 then ((0x40000030160030000050027c438e44916085100500401f03101000001800c7e400400309600141d02800b0f30034ff00000600000700000200612b0090070010040020000020014b000901802100000a00016124c0000005a61c9718000001 : ℕ) >>> (12*j)) % 4096 else ((0x200049e7400201c028020020040100101600015802006048278b10020001c8920720100100500c004010050000040082f0018340f0130000000282c0260000080305e14c1b80c01202423001000d95eb81000005008005 : ℕ) >>> (11*j)) % 2048)) else (if k<144 then (if k<143 then ((0x2cc01c0380200609807000008000cf801004b28184fa01c024010000020b4028008260005e0000080a40e1af00600000152048110050030151040000216c0100003a01c0000d0060020200080400e0080100600003000029 : ℕ) >>> (11*j)) % 2048 else ((0x2200c088023ba0280180203602cbbe960c0020000010100000540e00c000010030000000c0000019b80002100f8e40801800c0008e00300201c0f80246edb8008030540dd08800038002310000020141381400002c02807 : ℕ) >>> (11*j)) % 2048) else (if k<145 then ((0x5e02500331a06f00100101500600200500902203b1d080600f0020104ed00900a00a00100c00126701101581f0090010010063891380018550000004310003fe00701c00c00400504570800d00312e31782000300400361501b0030010127ae : ℕ) >>> (12*j)) % 4096 else ((0x404701d03300400a01882b0010010450000000070080160350006b600102001907701b0000080000190030030222b20020164270030005b200000400002900204e03747600001301701300181500200506d0257880010080010320020135fa : ℕ) >>> (12*j)) % 4096))))) else (if k<161 then (if k<153 then (if k<149 then (if k<147 then ((0x1c0005eb29900a43b00102a0150110010320070054206980050420640012d065800d04b01206d00101f74200300000600700049800773d0040220010020004c500100b44200205900f00185804c00000301100900020008a0000320000bd002 : ℕ) >>> (12*j)) % 4096 else (if k<148 then ((0x600e0008310075f507e0080012c77330023860040000702890ac00300d0100040061f95e800e02701300b01401f08300065700d00000901a00600408d03207520300400001301910104509700b00200069e3660075e401d002001005014015 : ℕ) >>> (12*j)) % 4096 else ((0x40003f803004004000220b00240f816002016fe2fd0080523700505005b5c80d006014028040040181c0020262204e80700203402001cf0000008a60080080300216d6180083146c24c000360e20540006d0380b4000e3 : ℕ) >>> (11*j)) % 2048)) else (if k<151 then (if k<150 then ((0xa0880103e0001302402c0020200015600014c0001000e0a87781e00006c0000300498bb000b7980040003600972158ca804400c01014025aec0080820000c010006e2008010069880062282b0180200000045c17801007 : ℕ) >>> (11*j)) % 2048 else ((0x650040002c50020017d201a84c0185b000500a0110042a200200200300d0060170000020000bb00001200500100300b00201401d3df00e00280200500002701905e00e00000c0007d638f84100705000100100b00102200000003e009006001 : ℕ) >>> (12*j)) % 4096) else (if k<152 then ((0x3800400804000000024a700e044028080080140175a0240141c81405a0100401202004802800d7e0000000101e00400016004254004b30920001481c2600080400101cf440d0190026a5cf05807400401006006000017eb : ℕ) >>> (11*j)) % 2048 else ((0x40386881d0cc00003e3807c0040503e08e03c4f805000006a700200200c0603800dda402000cba00001801004003b081d01605c030010620080600901aacc00007000b517706400e008000005100003b8c400400403802 : ℕ) >>> (11*j)) % 2048))) else (if k<157 then (if k<155 then (if k<154 then ((0x6f0125a110202702601700102500680f03303000b01459b00000000600b0042180020000007f800b1070000050060047f50010200000350030d90f200868f00000c00000b00231c32801f00a00000300000d2100bf00200200000400100200b : ℕ) >>> (12*j)) % 4096 else ((0xa2011bf0040291d01d0010100300000201e00800721000128010000020000f00600015c028140002440302e0100d801398026029338000017106700300600002800019b2c6c000e8000c1600100e00029802018000012b8 : ℕ) >>> (11*j)) % 2048) else (if k<156 then ((0x10020180300180e0020000196f00000c028000020280580400002c00e5201200800009cb454001ecc16801c37f6300401ee18b4036000025e9afe0040202f0080cb7703704a000001f50040740080ce4800002804 : ℕ) >>> (11*j)) % 2048 else ((0x201100300023b0004171882d30d52650040da21001d00700000079f1d70177cc0000850020000010398046a700300f10300000200001500400c00300002f0005ff00001d0070005e300000000000200a0000260000010177c101f136001005 : ℕ) >>> (12*j)) % 4096)) else (if k<159 then (if k<158 then ((0x32a0121143000a6f40d0020020040a00100000000003002054028818e40000124b002020020c80000002f8022ec0022f80800a0080484d0001a800805018000000050020080500200da680380200802c0353d1c200002fc8 : ℕ) >>> (11*j)) % 2048 else ((0x652a4001e40081b8018020000000208000001802006000005db001000000bc003002068020160000301500d00b2a89700d0601851cf9b008010020070040140080e0140000080100601c0580402ea90098010060b803530 : ℕ) >>> (11*j)) % 2048) else (if k<160 then ((0x41a480005002018000110060700200b04c0f001001008b702900361a008008020000000180201409802821a800001080001001400035f4bfb0040bc00c0480400308401c008020000080380301a0000000f60bdd89188a : ℕ) >>> (11*j)) % 2048 else ((0xd5601eb801807c01c07085000008530020820073801500c01400002054ab36a8010e40d00a83200a0084740400c71329801046048000040200000a80300400c0181f5140000080501004c008000000180b81102c06801021 : ℕ) >>> (11*j)) % 2048)))) else (if k<168 then (if k<164 then (if k<162 then ((0x205c51a4b00400c00e7b0000000380405e0080181c00e0acf680015c004890010040ac0000303a1ec021543d4008088e20054280380b0613680a80500c01c1400101a3f401379310007c10070563e00100000800400012 : ℕ) >>> (11*j)) % 2048 else (if k<163 then ((0x2014c0682900200c0980f00600c02a8300600c0100200515800000004018020030040080100ffb600c058000300042b00cffe0043200100a003f680400e0057b8010140d40600d73800000801000304020030040000087a : ℕ) >>> (11*j)) % 2048 else ((0x34004004a300662c00802064011a58021d000c000055c66780d8030080080101a06801c01802010010018040180941e801071ff00f06607a0280500d00a0b40f065016f90008bf1200040106a6d8abc2f8010aa0087e003 : ℕ) >>> (11*j)) % 2048)) else (if k<166 then (if k<165 then ((0x2fc000180005280000002105000400005008000018120000080082d002008009930020080380100e7381200007a000008060340081700100000c0200a34e0080100d00a05c163cf00a055f98150089cc03cfe0001180024a : ℕ) >>> (11*j)) % 2048 else ((0x201c0f8020700240080600a04007004010cf00c80000a0043b8122500040700200e00c0501800a02c01180000000180000220540012805e0d002000064008067743ac03004048c3e002a68013f00040080a0050f009804 : ℕ) >>> (11*j)) % 2048) else (if k<167 then ((0xbae03c0000302a008af8000043ac451477ca0883a80d09805000002000094030304420080400353c0000080e00200e1702f0040356485b00200c01df600a0040104e00c1e40013d0440240ca17006018179cf03c40002800 : ℕ) >>> (11*j)) % 2048 else ((0x600405100001000200004e02705d06104400400101000800400500200600700101942800400679e0380c500170500207900501c00001b00007d00a00683c22603f00224100500f00000500f00302c00400207d4c600b00a00b05800b512002 : ℕ) >>> (12*j)) % 4096))) else (if k<172 then (if k<170 then (if k<169 then ((0x2ce641819340224098020520740d01000604c088010360743981500600c0b0010500215600900200000800056334748c19d800c0000c7b8014020153ea5040700304a0680280900ae000d8450000040181bb8200800005 : ℕ) >>> (11*j)) % 2048 else ((0xac0001ae00c00407601f00201701c0000070005f900500800100000400700000700317d00700a3320c90080000020000090020000000010000a900c0040040f322200104700600347000102103100037f86100100673500041a00c0001fe00b : ℕ) >>> (12*j)) % 4096) else (if k<171 then ((0x77400a9c00201c014008010042cc138110074bc8b00701236c0100000e01806cd285c0000b80500200001000000002ca80300400c0100076a0602680102c00401fdf08e0280300100d1744ff8901a008078032476940000a : ℕ) >>> (11*j)) % 2048 else ((0x78a00012100126661d00101500000946c00508700800100500300201100500000700000300000000900000580900200401401202402c5c013f00a2430032530090040700062b600000000500f0010050020030023260481ec00100000672b002 : ℕ) >>> (12*j)) % 4096)) else (if k<174 then (if k<173 then ((0x2bef80000700c0280000369c42c248041b40200080197e0040220273748e6c0050001880303c1120d0018000000040400000202403833040310062580060773d00100403c00073002000018000000200680803401804800 : ℕ) >>> (11*j)) % 2048 else ((0x76d0e500081400200300000600001d00479900c0017734060760000040260870003ef5a00050000000030000001a20a90a90004f300700500600306b0084b201300753300221702f0020180031f600312700a0b400000d0010250000050110f5 : ℕ) >>> (12*j)) % 4096) else (if k<175 then ((0x5804005053000000000040060040900458e3bc0300000a04c04828aa6008000000000140100500004400807a720080100f0e60000000400a01d56f5118cb88018070000300400d0200749f80200800c0e80034a0700f008 : ℕ) >>> (11*j)) % 2048 else ((0x7394020000b621700c00200700700700001000100b00a0217e500200103b00000000274800907701816702f0000130ac01502400100500200100602a06b01900003502700558d0250110b20042c301e004000000000000825001054003011000 : ℕ) >>> (12*j)) % 4096)))))) else (if k<205 then (if k<190 then (if k<183 then (if k<179 then (if k<177 then ((0x6400c00003140008050015a2352da03f03200105803006609c81e417405c0a00000e370040010ba02c0000100400c0b8090020280000114c0500400600601c0009f00000c0180800a0280505a001d500103f0061f40f008 : ℕ) >>> (11*j)) % 2048 else (if k<178 then ((0x4403900400000e01302700900f2300016f400c00d6a300403d2de7bb00001c0010000011bf01400c0c200500300000000357600200000301700000a0480000040010000003dd02000247700a80e00800e0030110217cf418001008007004000 : ℕ) >>> (12*j)) % 4096 else ((0x13402e650021e80100100a004b1801c780040c0018680540101300c02004805000002cc80900cc40078210080040080402800c0180500400c0106829beb0008000020041a0920026580116a008010058020000082080a : ℕ) >>> (11*j)) % 2048)) else (if k<181 then (if k<180 then ((0x64800000102f00202500012c00300f0052c200a00e00f0050000010070220011dd12c00100300800180800630d00100900000600000500100b00200400305962400000400401504500b00c5a900100308378500502500809a60c00f005046014 : ℕ) >>> (12*j)) % 4096 else ((0x120041a16c016cb00c00204403c0000c0039fc00bf2000038007031a200c458000120180000004000002b9a006048018000000080bf4101e0000d000363dec02ef603214003800000d28017a20ae04001815949ab009000 : ℕ) >>> (11*j)) % 2048) else (if k<182 then ((0x3360335780010a000034c205601c0480000000802061050c300c5255d200805803012008000021bec200000200a0100e80402e01803001005b3c07815006004050000120060a00402f4fc6a80035a0380680000200040000 : ℕ) >>> (11*j)) % 2048 else ((0x80100200e520020020040240100200a00811803006004218031860c400801f31294000020060000082c000040160260160040500a00e5480577c006000ea00103a0087f00000000c0000d1214740880300400000000 : ℕ) >>> (11*j)) % 2048))) else (if k<186 then (if k<184 then ((0x1200400800c32801a0420180364090010031cd0192fa00000c02800500100100800501100302d0020060148130010df03d0010020590010030230030090cc00100e01e00100101000102d00300400b03500400600802600001f0040020001b6 : ℕ) >>> (12*j)) % 4096 else (if k<185 then ((0x1a00001305200100500500104714d0001a40020040034712462da00131501403700000802c00308500200100200307902825303a00300001b0000100b81c901100900300700000801d0026540120630af1f00d500082d022003003009000198 : ℕ) >>> (12*j)) % 4096 else ((0x20200a0070020000000100824c1c0000c20000180007a01c1e7e70660041000301afb4010c30880940a00000a02c0084d009a380080000000400003004054048020540f80100700604c06005558074029ae0040341f030 : ℕ) >>> (11*j)) % 2048)) else (if k<188 then (if k<187 then ((0xe7e0000100e0019340002f012008000000000041d88105000001e8608400c0001700231c020330000187a86e34e088008080049e40381701000400801010e08003ce00400001a150100000000502800c0000110014402804 : ℕ) >>> (11*j)) % 2048 else ((0x180c00014deb4000150040284200a108000002cc05c024008020000140100402004835802d4c0324902201e014079a100000c0281301c000028010001540100b00569c1380201c0012000000001c0005b0000100808e : ℕ) >>> (11*j)) % 2048) else (if k<189 then ((0x64034020060300100080b000c500281000e0001c81001a008aa001014000010851340000a8050018f829000014010088d900b26c0180400a24410bd89040e40e01b00004c0180100400402801e9c0140540500400c01012 : ℕ) >>> (11*j)) % 2048 else ((0x1d20b73c8271dc004c6800ac80b0018030042086b82e012008d781601c0c82800101e0980080304401553ce30033a80414d02a5680280104400c0b8010200042f00004006c0e001018000028060060100182c00e3f800013 : ℕ) >>> (11*j)) % 2048)))) else (if k<197 then (if k<193 then (if k<191 then ((0x10f00582e04b00800200101600200000346a07e03305600801e00100063101561100800400103800000100c55800001600c0eb00002200300049700400242600200100201c0014e209c4860531480d701600225600000f029000003036004000 : ℕ) >>> (12*j)) % 4096 else (if k<192 then ((0x102a80078b3741bf2201040c04bb900a0001b8040000000000a006014010001c80000200151e0600001700021c43806028004060000020f807805022040008080020000131f68e2545080074f726d6012c740a400007 : ℕ) >>> (11*j)) % 2048 else ((0x4047b500b01e79406802002014038040820080caf2136004078c1001f000800f006fe0030010000580a00000958039fda00800002803002010078d100400f420010400340000000e00001b27004088000020123b800802 : ℕ) >>> (11*j)) % 2048)) else (if k<195 then (if k<194 then ((0x409001cfc00001efd0080202600600a0080107d00600f33801042020010040640022883a0058fc0300c01a00c8b83c07c4bc0000002a080800170080000846101842a31853003e04000030ac00101805002c5803028 : ℕ) >>> (11*j)) % 2048 else ((0x3603f00000646300900104100000100103300000083300203301700b3c102500700803e44600301000000600213e00a0004c900200505527c00003700600200703b00000c00202700100000500002001f30300200704600901e0323b4 : ℕ) >>> (12*j)) % 4096) else (if k<196 then ((0xa6d77800001005d348c03902800e5583700000800ef100a0448b8070e83dc02001008004000020009a80cc930780101000100a00005007004000010000000a0488502c32500080015a09c488026da24c0985c00409000000 : ℕ) >>> (11*j)) % 2048 else ((0x200001e06800300303b03400107600005900500001800708104626600300300005300500a02205c0001a301d00100301603a02e00500016c83201400101b01e05e03901d0000f70010050030000c700155600300b00352c000003000007002 : ℕ) >>> (12*j)) % 4096))) else (if k<201 then (if k<199 then (if k<198 then ((0x10ef00116a01d2df00600000200503100201a00b04b75b04380c08701400000000b01c02300000100000100000100c00141c00700100200600000302400200200d0562e200100300608705301a00033100c00100800500f22800007f005007 : ℕ) >>> (12*j)) % 4096 else ((0x807ce80200513a008000030ac004048050000146f8580001440000a01001dcc8010040000081a0220d80091102402d3800600e0280174a00403c2200500c00001808014b25d000201c02852000006008008110180417f001 : ℕ) >>> (11*j)) % 2048) else (if k<200 then ((0x4010071f20180980201f0020040f01300600c03804000004010040f00140103600468c1403200000b2383affa00b0500e0240443a805006000010020100000077902e00c01803008008028000000080380001001000843 : ℕ) >>> (11*j)) % 2048 else ((0x1441090060170170000010030080083b200278b13c00200300c06639b04400200500146700475f01a6b30030223350c804609203502d00001500c06506b00300000381b00101e00211785300b00156d08c000002061106005012005034006 : ℕ) >>> (12*j)) % 4096)) else (if k<203 then (if k<202 then ((0x103d02700276748000000543e00001400100800403200751c1b70080160060010006fc0010160003c881104400001b14600701201600900405710512000700700013106002f3b800100013000201200101900400b00200100125f01201e00b : ℕ) >>> (12*j)) % 4096 else ((0x240080a0000000240de5b69200858801028010037320041300196002002401001da9c1c000042d8014028005e72a8aa00002218009802001ea40000d1c802c088020000940000100e014008060080000282d000fa80082c : ℕ) >>> (11*j)) % 2048) else (if k<204 then ((0x69324709d0030005e000c02101b00f02f0210110200010000060000400200010600010008380000010000000024ee00701627b00600200400908f00000000500500d0c900008800d0000140000290040060663aa0000020000030010060e9000 : ℕ) >>> (12*j)) % 4096 else ((0x17000c0101a01c0144200734400002800000020000040141f8836f30000110328400000475cc80140000080400a090000c54fe5c40080414c0c00000200747c038020000002d0031e60200001d01fbb00589a04215420028 : ℕ) >>> (11*j)) % 2048))))) else (if k<220 then (if k<212 then (if k<208 then (if k<206 then ((0x3f43c010072560080380100a00602017007134fc0000060000480e04600c0000200605c0580000207010806006004008000080040900201e0040300301c02c020090503138d007102008020050000f000802dbc008018d3 : ℕ) >>> (11*j)) % 2048 else (if k<207 then ((0x352c4001360040680280502a03804811d4001804004da40040003925a0080a00201410c000000036d44180103e0000064300133c0081d0b80000a015e160ac030030060300002d00045c1ec2500600c1b8440120080a0b1 : ℕ) >>> (11*j)) % 2048 else ((0x80000086f22e050008010001480482108800840000c2e00ee58030061e40800ff8c97c228080000080100000601c1000bd2e0480006d0000040680c0062480200500c000020c60021840200102c0bd098ca00000c4e0f8 : ℕ) >>> (11*j)) % 2048)) else (if k<210 then (if k<209 then ((0x11907300c44a00200500b0e11ee00100300000000003c0684570030465350030160000001a900000d0025fe00401c00517400008100050900500f00d08704900329a85700c00a00018601a00200175600000100603707620a55201981d01a60f : ℕ) >>> (12*j)) % 4096 else ((0x100405b00a0e0570020000300080300c008098071720001f80605f6440200070a4ef4601802001c0e80200205c42040018000000000192301c80f007c942002771800800019002610000080100000681b00000400001 : ℕ) >>> (11*j)) % 2048) else (if k<211 then ((0x210082b000105b7bc00003c0030100fe00400300600a0000023bc0000000000f30360000024ba0000067b106400000000000a00101a0090f800600e00600300900c8242f201931100100d00001800302006201600000100303b00500538c000 : ℕ) >>> (12*j)) % 4096 else ((0x140c80480100d0fc040010020333301200401001d2d0042b4020000000903200200e0bc0b0020000148e81300055409cb400807405ff1000026770e60025640c801008001a903d0c80640017909e0080000b00200008e22 : ℕ) >>> (11*j)) % 2048))) else (if k<216 then (if k<214 then (if k<213 then ((0x12e700d0090430004b600a00400002984927460e00000000200d00902e00100100301609b0010017c500059d00000d0050020da21f25a01700000000000100000206900d00a00078c06503537f10102b00003100001e0000e3009002004020 : ℕ) >>> (12*j)) % 4096 else ((0x1e000c12e2039406f22852000006cb80301685804dd900a00002802dca000010000000380421304200c0b0000062d01781600200400009002058838180f400c15694088006340031881f00e00000c0080000b01812401562 : ℕ) >>> (11*j)) % 2048) else (if k<215 then ((0x30050e880000e14000e00c02600700002801002e00a7a777200300000e0020020117de0722e50d90161157a42bb0000f305753c01601c01900100000209100945e00347d00000800d00200800200000901200000000700000201d001003001 : ℕ) >>> (12*j)) % 4096 else ((0x5a008e08010080041500800000c020020040000482308a04c023a3ac608c0082f01a000050851348d07501b01a0a40180501204c9200305000c08802002044570c200001c010004d40015c80201218800004e14098128cd : ℕ) >>> (11*j)) % 2048)) else (if k<218 then (if k<217 then ((0x2a0200280202001000000004060078030060d00100d006014018050010fc00000022020138060620d00054c0200040401e01e001892a1caa00401005786004020020600440200101400401d4300a0140280209400400cf1 : ℕ) >>> (11*j)) % 2048 else ((0x538c0bb30c8003c020080002000988c0f220003c02039a800000f018086445000080016bac5802010a0080204060f7f2880787c08004580806010702c680b010a80e15008101a00 : ℕ) >>> (9*j)) % 512) else (if k<219 then ((0x881400000008c0240982e0b41a003803002004000060000000c8d901009404800b100d401800eb2030ff8510900040004f006000008000440080601200000c3f0000020954bbe9008008002290000f81080a00001000000 : ℕ) >>> (11*j)) % 2048 else ((0x201c11802036000000000ac0080adec00b2ec180f70000080149500000c0802f00a00e180bb2440202400f016864208010d6004068060142181e8000202d8ac47800602400008b1751808809002020018211da00000000 : ℕ) >>> (11*j)) % 2048)))) else (if k<227 then (if k<223 then (if k<221 then ((0x400044f00100800002b600003b063f38776004000160000002e00000001406000c6a00006801003d54008010084bc000150019701200b03c0080000000000c0001eba016c000070000100295900c0080280000c0140000b : ℕ) >>> (11*j)) % 2048 else (if k<222 then ((0x7f90031cc00014c01000004884407600364b00100400106900e0075db5b801100101e00000200200800200000012e00023601100100702800000748901151a0020080d600000068d0000d80d30071a700100105c00b00a50b000006002005 : ℕ) >>> (12*j)) % 4096 else ((0x4a6f80480003c005a7e1b0020076311118c044238000001a01502500d8500000001a000040070000bc0d00000e01016814004d67810000130cf7f00003800c05036004003ae004002028020390b00000502c3aa00000802 : ℕ) >>> (11*j)) % 2048)) else (if k<225 then (if k<224 then ((0x48000032b005cfb800abc0000200601c00400801c9401f0f01f0000440503700a0200171e01c01400836012b98008000000e4008020000100000800214c0001100400403001006027288208700881180056a788e1806 : ℕ) >>> (11*j)) % 2048 else ((0x800200001800200100202704500000203985f02d00a01f00b00216226f00000900029d0010000410020110000062aa00300000202f00300300104a18a00000200100002f0210010000000011e300000b00304100000200000a012000000795 : ℕ) >>> (12*j)) % 4096) else (if k<226 then ((0xa1c008020a0040ae80080500000801e4c01a04bc88000480080100e00010c0000d0100080100001e02004013a6801c07028130024018010042d00280700293b730030080000189618e004e00010320100380501c0cd549a6 : ℕ) >>> (11*j)) % 2048 else ((0x8f23c01a80e0000001d023022000070000023840400300029000000000010000068540000200000a9840100000002400003000038008000c4000048414ae000690000021ec0001d092024740082e20b00001500a01826001 : ℕ) >>> (11*j)) % 2048))) else (if k<231 then (if k<229 then (if k<228 then ((0x200c0d003c5c00c408080020000380d0025ba2d02800000400802001a90000060180000000a00a068010010240040000200602409804000000000030400d40202005c0100010f0680000470c01a1580580405c00803800 : ℕ) >>> (11*j)) % 2048 else ((0xc0410000080223166e77b900200301300600100300200800200600000200010000000182c00c0450037e800300a00300319700301300000007708a00300c00305401800200c00100222c00d00000f00000000100100100304c06e04200301a : ℕ) >>> (12*j)) % 4096) else (if k<230 then ((0x84500600003400800601b05800000200c00001500001d0000040070970011ef03300f00000e07800007300d02c00100102c00000003305a01800000100500701a00600200200800071100500000046b0390064b901205b77f1d101300900100c : ℕ) >>> (12*j)) % 4096 else ((0x401c00001000240000600080181780000400002835002f100002c01fc3c054f600001c0081c00e01400033000000cc891000000cd80c001a2c0982cf4c0380c0250000a86c8000023ac018020121400381e0c899c00000 : ℕ) >>> (11*j)) % 2048)) else (if k<233 then (if k<232 then ((0x400f9480000012c0700a001f8e1c8003f6002a380c00000c0180200006845816fec00c004e40300441f8b87e802800004d54080090008ea00002800012008098170000401935300c0c4548001d002c030b600600003002 : ℕ) >>> (11*j)) % 2048 else ((0x6000402078000004006e00120040700300c00c0080b0a0020de3bd0007940181503d8580180f14a0000304abb8018010000e20019c00d08414803802010014078000180000500300006c04ac000002c00a4700000009051 : ℕ) >>> (11*j)) % 2048) else (if k<234 then ((0x540000c80000206c0001400982000c5923c1ac00000018960048030ee00c05800010050010010180700100200ad6d6a8320592f422804dc800000024fe40000080b002000008090b603c000020460000983701c035aa80c : ℕ) >>> (11*j)) % 2048 else ((0x1ef4410000000004d : ℕ) >>> (10*j)) % 1024))))))))

private def factorAt (i : ℕ) : ℕ :=
  let k := i / 64
  let j := i % 64
  (if k<17 then (if k<8 then (if k<4 then (if k<2 then (if k<1 then ((0xa5cf6733799c9637198ac3e1b0780bede2ef74b95c6df69b1d8ac15fad566ad53a8d3a974aa2d12833f9c4da6b33994c2592993c9247218f47635178ac52250f8742e13088341600 : ℕ) >>> (9*j)) % 512 else ((0xb8eddb5ecfb16bdaceaba96a1a5693a3687a0e819de6b9a66597e5995e5192e418ee398ce2d88e1d82e097f5f77cdeb79ddf74dcf735c9705bb6ddb16bda568d996458d6157f5ed755bd675855d56d51 : ℕ) >>> (10*j)) % 1024) else (if k<3 then ((0x94727649c8b9031fe34c638bb15627c4988b10e1fc2d84f0960dc1981f02603bfd7f6fd5f8be57bef5de8bcb78eee5d9bad752e85cbb8f716dddb9b716dad7dadb596aad1d9eb3b66ecd595b2963ac4d82b015f2bd577ae7 : ℕ) >>> (11*j)) % 2048 else ((0xccb96f2ae53c9b92723e41c7b8bf15e23c3f85f08e0dc0f7eef9de7bb7756e8dcfb97726dfdb3b5b6aed3d9fb33656c9d8fb035deb2d5daaf54697d29a4f46e8bd15a2342e84d039ff3f675ce19ab33e66cc79832f658ca9 : ℕ) >>> (11*j)) % 2048)) else (if k<6 then (if k<5 then ((0x88387186985f85d85985385184183f82982782382181580f7f77ed7eb7e17db7d37cf7cd7c97c37bb7b579f79d78d78b77977376175575174f74b74573772771f7137096fd6fb6f76f16df6d96d36cd6c56bb6b96ad6a36a169d68568367f679 : ℕ) >>> (12*j)) % 4096 else ((0xaa9a9fa93a8ba81a7fa7ba75a6fa67a63a61a57a49a3da39a31a21a1fa139fd9f79f59ef9eb9e39d99c79ad9a99a399b98f98998597797195f95995594d94994393592f92b92592391d9079058f98f58ef8e98e18db8cb8c38bf8bd8ad8a589b : ℕ) >>> (12*j)) % 4096) else (if k<7 then ((0xd4fd3fd3dd2dd2bd21d1fd13d0fd03d01cf1ce5ce3cc7cbbcb3c9dc95c89c77c73c61c5fc5bc41c31c2fc25c11c0bc07bfbbf5be9be1bddbcfbb9bb7b93b8db7bb65b5db57b51b47b3fb23b1bb15b11b03af3af1ae7ae5ad9acfac1abdab5aab : ℕ) >>> (12*j)) % 4096 else ((0x807c00dff6fe97ecbf45f76fb57d9beb5f4efa37d0be55efef6b7b3bd6deb2f537a7bd35e8ef43798bca5e16ef9777bbb5daaec375cbaddd62e9b74aba3dcfae7172eb965c96e3b713b885c3ae17704b7fdbfade76f2b76db92dc76deb6adb46d8d6c5b61db02d79 : ℕ) >>> (13*j)) % 8192))) else (if k<12 then (if k<10 then (if k<9 then ((0x9c9ce467173819b4cd766933459a1ccde65b32798ccc1e5bf2d1960cafe56b2b3957ca5e4e727192fc91e46f231915c8a64471fb8fac79e38719b8b4c58e2bf1598a3c51627312d893c3f61e70f1873c3061630af852c28e13b091842c1ee0f306981ec0e6057025 : ℕ) >>> (13*j)) % 8192 else ((0xb7bdbb6dcb6e1b6cdb4ed9f6c3b5edad6d5f69fb3ad9becdb669b22d8cec2b613b07d826baf5c5addd6d6b37597ac1d5f6acf565aa4d50ea7b537a95d496a3f511a82d39e9c74d5a65d2f6963499a46d1be8d7459a26d11687742fa10d06e7e73eb9efcf0e77739f : ℕ) >>> (13*j)) % 8192) else (if k<11 then ((0xd7febcf5abac9d58eab7557a89d34e94749ba2fd16e8874239edcede73f3639a3ca8e52728b931c8ae3f71eb8ebc72e37f1b38d1c63e2e714f89dc3be1c70cf855c21e0ef06f835c0ee01efff7f5bf9dfa6fc37d5be5defef7379bbcaddeeeef75db91dc3ee136f9 : ℕ) >>> (13*j)) % 8192 else ((0xfbafd9fe97efdf7bfb77d97ec7f60fab7d43e8ff44f93fc93e3df09f81fc03ddbeebf6dfb67da7ed2f667b13d87ebdf5c7ac7d53ea5f4e7a47d21e8df3e79e7cc9e51f237903c73e27f0f785bc2be09f0277b3bd1de2ee9f707b7fdb5ed676abb3bd9becc765fb05 : ℕ) >>> (13*j)) % 8192)) else (if k<14 then (if k<13 then ((0x921645f91064198f8e3dd8f163b18eb63a78e5638f8dae3638d4e3518cbe3298c2e3098c0e2ed8b862a38a46275899e26388ae209880e1fb87d61f187a61e5871e1c186d61a1861617384d610d83fe0e7838e0b182ae0a1822607d81a605f813603380b60297f9dfe17f4dfaf7e75f99 : ℕ) >>> (14*j)) % 16384 else ((0xabaeae3ab76ab9aa76a97aa26a83a9cea6ba97ea2fa7ce9e3a70e9aba63e987a60e969a5968f7a3b689fa19e861a176851a0f6831a08681ba00e7ef9f8e7d19e6e7959dfe76b9d7e7539cde6ef9b2e6c99ace6ad9a0e681999663598a65f9973e59f965e58195ce50793de4df93664d7 : ℕ) >>> (14*j)) % 16384) else (if k<15 then ((0xc7ff1d5c6c7199c647143c4b7121c3f70bfc257085c1e705bc157001becefa5bc46f05bb4eecdba96e93ba16e7fb9bee5bb8fee37b8cee03b806da9b596d4db4eed1db386cdbb33ecb7b2cecadb24ec81b1dec59b15ec35b08ebfdafaebbdaea6b99ae5eb8dadbeb4bacfeb33abeeaf1 : ℕ) >>> (14*j)) % 16384 else (if k<16 then ((0xed7fb45ec8fb11ebf7ae5eb87aa5e99fa5be92fa1fe84f9efe73799be5f7925e12f78ddd3f71bdc076f7db476bbdabf66bd8ef631d847605d7bf5ddd70f599d637581d5f7571d547517d3274a5d22f445d0df41bd0673fdcfaf3a1cdff379cdcf36bccbf2f3cbb72d1cadf2a7c9af217 : ℕ) >>> (14*j)) % 16384 else ((0x8a8314c627dc4bd88b3114e21dc3a9874b0e4e1abc337863f0bc6162c2b584b7090e10fc207836f06ae0b2c0f9817b02de058c08780c300adff8bfcd7f16fcf5f9bbf0b7dfefb15f5cbea17caef88df0ebdcf7b82f6d5ed5bd9d7b2ef5e5ebabd437a3ef37de5fbcb5792ef14de27bc1777c6ef2ddcdbb89 : ℕ) >>> (15*j)) % 32768))))) else (if k<25 then (if k<21 then (if k<19 then (if k<18 then ((0x9f9f3ede7d2cf6d9dd33b3675ace379c3b37ee6f0cdd79b6336566a8cd2999fb30ce606cbe9976b2db659dcb0b95b72b0e547ca7d94af28e6501c9df932f258e4a2c91f920723be450c89790d720c63fdc74d8e731cbe394c7058da71b3e364c6a98d1b1916313c5f58bdf16ee2d7c5ad8b4715f62a9c549 : ℕ) >>> (15*j)) % 32768 else ((0xbe237abef52de9fbcd378aeeebddd3baab74f6e6edc51b8737026df9dbf1b7ab6e8edbcdb3db63f6c3ed42da2fb3b765eecaed94db237640ec78d8bdb04f600ebe8d789ae0f5bceb47d65dac67585eb07d4a9a8274e7e95dd243a44f486e8fad1e3a3bf46e68d0d18fa2474436876d0d5a143427e829d029 : ℕ) >>> (15*j)) % 32768) else (if k<20 then ((0xea0fceaf9bff321e5fbcbd7977f15de22bc297848f063e09fc0cf7e9ef8fddf3bb8f75eee33daffb49767eecb3d8fbb16f615ec19d6bfad07587e9dfd3a7a65f4a4e917d217a387468e8c5d163a1c7401e7e5cea39bd7344e5f3cabf9537260e48dc90b900f200e3ebc7838ddf132e1cdc23782eefd9df63 : ℕ) >>> (15*j)) % 32768 else ((0x90418ff98f1d8eeb8dd38cb18c478bfd8bf78b218ad78ab38a3589b38909884387f787c787bb87a98771871d855184e38495843b83ed83b1835d835383418321815380bd803f80217f437ed37e9b7e917e797db77d8f7d757d597c1b7bef7bd37b7179937957793f7925787977cf770376df766f760f7603756b754d753d7525 : ℕ) >>> (16*j)) % 65536)) else (if k<23 then (if k<22 then ((0xb4e3b3e3b3cbb31db2b7b053afcfaf6daee5adffadf5acafacabac5bac37abc5ab71aa4daa3baa35a8d7a88fa76fa70fa6d5a6bba65da58ba535a4e1a3c7a3a9a397a379a24da1fba1b7a0f1a0d99f8f9f739f619f2f9e8f9e3b9d979d319d019c2f9b639a4f99f198fb988197a596fb9539950994e7924791f991f391bd9199 : ℕ) >>> (16*j)) % 65536 else ((0xde97de5bdc85dbafdac9dabdda77da0bd855d77bd69dd591d513d4e7d315d1c3d06fcfefcfcdcf9dcf89cf65ced7ce15cdf7cc61c881c827c7e1c775c731c719c6cdc691c665c5a7c4f7c455c39dc37fc2a7c18dc18bc17bc12bc115c09bbee7be8dbcffbc45bb69bb43ba2bb9a1b91bb6efb6a5b69fb69bb66fb659b587b56f : ℕ) >>> (16*j)) % 65536) else (if k<24 then ((0x8cbac61fe304f16178a69c489e1f6b0f0d8783c3b061ba30d2d862dc2de6148308f5846cc1d4e0e1f06eb8339c190e0bd30499803cbfcbdfb0afc957de1be9b5f13ef82d7ba1bdb7dec0ef5d17adbbd1fde566f27778c6bc32ddfd2eedf776abb56dd9baec217559ba005ce8ee6cb735bb9515ca42e43b717fb8bf5c50ee17f70bbb8355c02edff1 : ℕ) >>> (17*j)) % 131072 else ((0xbc96dd44edf3f6ec5b63ddb0b6d21f68c1b2e3d94a6c717618fafbfd7caebb5f5a0fab81d55bea123505fa7a3d2cce952f4a29a431d1ece8dd346cfa2e4d15268a8b4345a193d0c2e856b429fa049d01667c6f3d0b9e06cef4676f336c799c8ccde662df2f05967bcada650bb273f92d0c921e444f21a5906fc8256403b1f338f76c759637ab1ae5 : ℕ) >>> (17*j)) % 131072))) else (if k<29 then (if k<27 then (if k<26 then ((0xfcfbfe337ef97f72dfaf1fcb5fe543f0d5f704fb1ffd2efe8cbf350f912fc63be265f120f7a7fb6afdb21ec21f51e7a6cbceb9e745f35bf9a47c98de453f20d78873c30fe06aef5e776d3ba09db68ed4576833b22dd8c0eaf87516fa7f1d335e8ee739b798f5cbdfe5ac7235b8f9bc756e28c70ba3853bc263e11bf07738017bf9adf93ef77b7ae9 : ℕ) >>> (17*j)) % 131072 else ((0xa84ae9b81a68f693efa4a66913da36ae79ef9e776795f9df8677939bd9668b5998fe644d9904e60cb97f265cd994d9e5165941e64dc3935a64be19274646a790c4e3fd18fe363f598fbae39a58e39637198d80e35bd8d346335f8be7e2e7d8ae5e252b8863620db8728e1b818669e17ab852461277841c60c6382f060a5b81a6e0533813ee03817fc65fcff7f21dfb01 : ℕ) >>> (18*j)) % 262144) else (if k<28 then ((0xea947a8d7e9d179e69e52c791bde2b67868de195f84a3e0be770dfdbfbf67ebd975f5d05d66375873d41174d3bd0f673ba1cd8173551cc6bf2e87caa272a31ca12f2845c9f972653c929f23c3c730f16fdc52cf0d49c33ef0cadc208707abc0e8efe2bbc0b6eb6dbab56e949b9edee3edb6d96d763b5576d301b41e6cee7b284ec64db083ec1fbafbbeb777ab616a979 : ℕ) >>> (18*j)) % 262144 else ((0xb6ceb6b846ccdcd98edb1b93616bebe4ed76a3ad547595d6a515d48dba818f4c9869186d160ba190f42ede8448cfe4f9e69737f466c91cd3a1997b32e44e5b26ca3ff93ef325ac64804c8a81913fb2252642d5c807d8faa71dcd6388fc670f8c8d313ca6233bc32df8599b0a6b61407c23498370b0351e0459c01dd800aeffe85fc56bf7a97df8af856deaa1bcc2f768daec7c5d7ffbaf15 : ℕ) >>> (19*j)) % 524288)) else (if k<31 then (if k<30 then ((0x91a5d8ffb78f0098cdef8c00b8998388861863f58609f8462b836ab8287981f3580e73802a37f1517ebb97da4f7a04579b3d76b95766ed7650175d8175c6775365752cf71f3b71663704ed6e1b56c5db6bbdb6a8c16a42f6a2c16a27d69e0f699e5692e7691b167a65674b965f9b654e564c9f6412963751630ad6267561f0961caf61c2d6191b6133160c7d60a1b60337602bf5f9d75f8b75e1d55db095b8d1 : ℕ) >>> (20*j)) % 1048576 else ((0x83d8cbec89df025ef6cd37a7babd12ade723ef15af7680cbab7e5d02dee7ee372e33b96875ca24ee27ef6d545b69e55b1c4ed8abb6b814b59c5da412ece963659f3b280cd90822c722f60176afd52d7c086bdf7f5c93cae46b571ddeb4e21592bbac8aed621b2af30d56c67aad73d55926aa1e955065aa0b9d4e09aa5737510aaa8766d3d8d69e16b4eb04a703ad37386977db4baa0a5c57d2cee694b3749b0fa4c4ad255f6922f9 : ℕ) >>> (21*j)) % 2097152) else (if k<32 then ((0x8e3eae30ee587e6d61b4f57e2865f0a6b79337de314577d40dda91375b5c5d06897332c5c8cfb71c59dc6ef570b935b9f6b6d1805b3e4b69925d9dfdd654fd587d3b5f24757b27f5cd1dd6c1b15a550568b835944f56415958fb8d60dd156c2255678b550f4d520e7543a9d4edc9530bf54bbd15146fd43dd75087a53e7df4e1ab5379c54cbc5d2e78949eacd27a0348521d1c02f45a5bd147d344f3750dd2942f5e50b74342bdd50addf427ef5082e9 : ℕ) >>> (22*j)) % 4194304 else (if k<33 then ((0xbb5a0b6f0386d493dd98847af79df4ba896952b7d1ab979d60d733b4ae626c2cc3dc997697f245846487a2c87d3b8fe43311bc861bb7dc151a582298f0391a604f69c0908d80bdaf00a295efc6cbd42e57a4ffaed1a55d8590ba8fcd729592de851dba5c6b5faa36abd8ed2b0e59d6f4b27d6f6384bebddbed77ae5adb1cd5b5196b6251d63b27ab0c935400b2a39515401e6a7fa634f63429b11dd2fabba5eb894bc6e69758d52d5efa56fdb49c9ee92983d22609a3bdf9 : ℕ) >>> (23*j)) % 8388608 else ((0x630f3eea12933010e7f801f29bfeb515d0b13ee1ef096e0b64b5ea7359a63f2b7f2e95b9aa6adbc15d5018269bfe4f49df28a399e3d17dcea8442fb422148a0df92d0418668054053fd74e9fd82a4f7ed167b03413cc5f69dc52c4ece11a7507393990a89b1d8b4cdd75260f5d7 : ℕ) >>> (25*j)) % 33554432))))))

private def candidate (n : ℕ) : ℕ :=
  let q := n / 4673
  let s := seedAt (n % 4673)
  factorAt (indexAt ((q % 14983 + (q / 14983 % 14982 + 1) * s) % 14983))

private def shortTrial (n : ℕ) : Bool := ([3, 5, 7] : List ℕ).any (W20CompositeOracle.properFactor n)

def isComposite (n : ℕ) : Bool := shortTrial n || W20CompositeOracle.properFactor n (candidate n)

theorem isComposite_sound {n : ℕ} (h : isComposite n = true) : ¬ n.Prime := by
  have hh : shortTrial n = true ∨ W20CompositeOracle.properFactor n (candidate n) = true := by
    simpa only [isComposite, Bool.or_eq_true] using h
  rcases hh with h | h
  · obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
    exact W20CompositeOracle.properFactor_sound hd
  · exact W20CompositeOracle.properFactor_sound h

end W20WindowFactorDispatch

theorem W20WindowFactorDispatch.pureCheck : FleetCertificate.smallPureCheck W20WindowFactorDispatch.isComposite = true := by decide +kernel
#print axioms W20WindowFactorDispatch.isComposite_sound
#print axioms W20WindowFactorDispatch.pureCheck

namespace FleetCertificate.WindowForest
open W20WindowFactorDispatch
private abbrev L := leafOKLinearDirect isComposite
private abbrev C := windowChildren isComposite
private def Every (bad : State → Prop) (xs : List State) := ∀ s ∈ xs, ¬bad s
private structure Validity (bad : State → Prop) : Prop where
  leaf : ∀ s, L s = true → ¬bad s
  child : ∀ s T xs, C s T = some xs → bad s → ∃ x ∈ xs, bad x
private theorem single {bad : State → Prop} {s : State} (h : ¬bad s) : Every bad [s] := by
  intro q hq
  obtain rfl := List.mem_singleton.mp hq
  exact h
private theorem join {bad : State → Prop} {xs ys : List State} (a : Every bad xs)
    (b : Every bad ys) : Every bad (xs++ys) := by
  intro s h
  exact (List.mem_append.mp h).elim (a s) (b s)
private theorem group {bad : State → Prop} (w : Validity bad) (p : List ℕ) (xs : List State)
    (v : windowPlan L C p xs = true := by decide +kernel) : Every bad xs :=
  windowPlan_sound bad L C w.leaf w.child p xs v
private theorem branch {bad : State → Prop} (w : Validity bad) (s : State) (T : ℕ)
    {xs : List State} (others : Every bad xs) (v : C s T = some xs := by decide +kernel) : ¬bad s := by
  intro h
  obtain ⟨q,hq,p⟩ := w.child s T xs v h
  exact others q hq p

private def siblings (xs : List State) (lo count : ℕ) : List State := (xs.drop lo).take count
private def maskChild (s : State) (T : ℕ) (base : List ℕ) (mask : ℕ) : State :=
  let chosen := (base.zipIdx.filter (fun e => mask.testBit e.2)).map Prod.fst
  let spent := (chosen.map (fun e => (e/64+1)/2^(e%64))).prod
  ⟨chosen.map (fun e => e/64) ++ removeCost spent s.tokens,
    s.exponent + (chosen.map (fun e => e%64)).sum,T⟩
private def siblingVector (s : State) (T : ℕ) (base masks : List ℕ) : List State :=
  masks.map (maskChild s T base)
private theorem slice {b : State → Prop} (v : Validity b) (cs : List State)
    (lo len : ℕ) (code : List ℕ)
    (ok : windowPlan L C code (siblings cs lo len) = true := by decide +kernel) :
    Every b (siblings cs lo len) := group v code _ ok

section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private abbrev a25 : State := ⟨[1151,761,991,751,3],44,1723⟩
private abbrev ba25 : List ℕ := [576706,507331,384451,393163,524237,294594]
private abbrev ca25 := siblingVector a25 16381 ba25 [6,10,12,14,16,17,18,19,20,22,24,26,28,32,33,34,35,36,40,48,49,50]
private theorem ga1 {b} (w : Validity b) : Every b (siblings ca25 0 4) := slice w _ _ _ [67228,0,0,307710,1048574,5529248,9865089,0]
#print axioms ga1
private theorem ga2 {b} (w : Validity b) : Every b (siblings ca25 4 5) := slice w _ _ _ [42249,0,63337,0,75361]
#print axioms ga2
private theorem ga3 {b} (w : Validity b) : Every b (siblings ca25 9 3) := slice w _ _ _ [185636,636191,0,1027371,0,0,178026]
#print axioms ga3
private abbrev a46 := maskChild a25 16381 ba25 28
private abbrev ba46 : List ℕ := [8388561,16775109,1572546]
private abbrev ca46 := siblingVector a46 322823 ba46 [4,6,5]
private theorem ga4 {b} (w : Validity b) : Every b (siblings ca46 0 1) := slice w _ _ _ [1048574]
#print axioms ga4
private abbrev a48 := maskChild a46 322823 ba46 6
private abbrev ba48 : List ℕ := [50321349,33550145,33554387]
private abbrev ca48 := siblingVector a48 1048573 ba48 [3,4,5,6]
private theorem ga5 {b} (w : Validity b) : Every b (siblings ca48 0 3) := slice w _ _ _ [8547561,5725299,9614773,257152974]
#print axioms ga5
private theorem ga6 {b} (w : Validity b) : Every b (siblings ca48 3 1) := slice w _ _ _ [14558925,0,63676401,251951420,0]
#print axioms ga6
private theorem ha48 {b} (w : Validity b) : ¬b a48 := branch w a48 1048573 (join (ga5 w) (ga6 w))
#print axioms ha48
private abbrev a58 := maskChild a46 322823 ba46 5
private abbrev ba58 : List ℕ := [129892299,75431882,67100615,112116545]
private abbrev ca58 := siblingVector a58 2096893 ba58 [0,1,2,8,9,4]
private theorem ga7 {b} (w : Validity b) : Every b (siblings ca58 0 5) := slice w _ _ _ [14550832,24182905,33554168,119859529,167561925,24016490,92222554]
#print axioms ga7
private abbrev a66 := maskChild a58 2096893 ba58 4
private abbrev ba66 : List ℕ := [1170259650,1793865669,292004034,268433349]
private abbrev ca66 := siblingVector a66 33554167 ba66 [4,5,8,10]
private theorem ga8 {b} (w : Validity b) : Every b (siblings ca66 0 2) := slice w _ _ _ [249698169,1491162528]
#print axioms ga8
private abbrev a69 := maskChild a66 33554167 ba66 8
private abbrev ba69 : List ℕ := [12191614917,4681038788,4672065478,7239992514,7175462855,2147466691]
private abbrev ca69 := siblingVector a69 401499209 ba69 [40,41,48,49,34,36]
private theorem ga9 {b} (w : Validity b) : Every b (siblings ca69 0 2) := slice w _ _ _ [2584971073,6382945334,99282020351,51063562664,1,1099376361464,8795010891704,49262865401931]
#print axioms ga9
private theorem ga10 {b} (w : Validity b) : Every b (siblings ca69 2 3) := slice w _ _ _ [2618603388,16267386051,11788685035]
#print axioms ga10
private theorem ga11 {b} (w : Validity b) : Every b (siblings ca69 5 1) := slice w _ _ _ [6382945334,40035580233,75262051505,74499480482,185296514623,162206863066]
#print axioms ga11
private theorem ha69 {b} (w : Validity b) : ¬b a69 := branch w a69 401499209 (join (ga9 w) (join (ga10 w) (ga11 w)))
#print axioms ha69
private theorem ga12 {b} (w : Validity b) : Every b (siblings ca66 3 1) := slice w _ _ _ [1747711616]
#print axioms ga12
private theorem ha66 {b} (w : Validity b) : ¬b a66 := branch w a66 33554167 (join (ga8 w) (join (single (ha69 w)) (ga12 w)))
#print axioms ha66
private theorem ha58 {b} (w : Validity b) : ¬b a58 := branch w a58 2096893 (join (ga7 w) (single (ha66 w)))
#print axioms ha58
private theorem ha46 {b} (w : Validity b) : ¬b a46 := branch w a46 322823 (join (ga4 w) (join (single (ha48 w)) (single (ha58 w))))
#print axioms ha46
private theorem ga13 {b} (w : Validity b) : Every b (siblings ca25 13 8) := slice w _ _ _ [49365,0,88895,0,119473,0,99038,276683]
#print axioms ga13
private abbrev a96 := maskChild a25 16381 ba25 50
private abbrev ba96 : List ℕ := [8388561,16775109,2337732]
private abbrev ca96 := siblingVector a96 451640 ba96 [4,6,5]
private theorem ga14 {b} (w : Validity b) : Every b (siblings ca96 0 2) := slice w _ _ _ [0,1048574,6873072,38064597]
#print axioms ga14
private theorem ga15 {b} (w : Validity b) : Every b (siblings ca96 2 1) := slice w _ _ _ [33554168,0,145951922,797538465,1132582123,2201747364,19669707598]
#print axioms ga15
private theorem ha96 {b} (w : Validity b) : ¬b a96 := branch w a96 451640 (join (ga14 w) (ga15 w))
#print axioms ha96
private theorem ha25 {b} (w : Validity b) : ¬b a25 := branch w a25 16381 (join (ga1 w) (join (ga2 w) (join (ga3 w) (join (single (ha46 w)) (join (ga13 w) (single (ha96 w)))))))
#print axioms ha25
theorem excludeNo28125 (b : State → Prop)
    (l : ∀ s, L s = true → ¬b s) (c : ∀ s T xs, C s T = some xs → b s → ∃ x ∈ xs, b x) :
    ¬b a25 := by
  let w : Validity b := ⟨l,c⟩
  exact ha25 w
#print axioms excludeNo28125
end
end FleetCertificate.WindowForest
