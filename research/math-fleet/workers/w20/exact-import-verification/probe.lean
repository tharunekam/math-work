import Mathlib

/- FactorDispatch104: isolated ordinary kernel computation for one actual 104-node
no281 subtree. No full-root program is declared or evaluated. -/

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

namespace W20FactorDispatch
private def seedAt (i : ℕ) : ℕ :=
  let k := i / 32
  let packed : ℕ := (if k < 30 then (if k < 15 then (if k < 7 then (if k < 3 then (if k < 1 then 1794590536549257764520626091438866436989536422479946514611910981189834274 else (if k < 2 then 8628073259192327818822486615350020511450775144977354312681861380758154512390 else 1358714291388936999493762340588056411916691486696958530533025198641234313472)) else (if k < 5 then (if k < 4 then 18256830963210979701915119972021278949077613897032680252964153338882205351936 else 5429542112742707544852424581534036809151245387543717223051707777217055621383) else (if k < 6 then 2277976598051655302498122217934627871701468521390883298443215806688575750144 else 1410020066887162426554515010895194206706983448599282663023556588961745802007))) else (if k < 11 then (if k < 9 then (if k < 8 then 10638641178702851784735737414244924814410918539000984235770500823439185920 else 2272165652721339677008674777302505178088077295627711814164695609577970401295) else (if k < 10 then 12288456600525724157270778487669438939770918469503907097035307372080242230787 else 1358719654626364472188681284371797114608281264531152126369018064676841591822)) else (if k < 13 then (if k < 12 then 32568437207464173592580626898482890042393170202541416121897311741327123351046 else 31292712184027911788386781560313322561272877442774652222300807534475904484102) else (if k < 14 then 19435425554405833419118386994637767117351119261071523161416496971618256898 else 62547392205210649184769803864601658958298738433305474979404728228446211)))) else (if k < 22 then (if k < 18 then (if k < 16 then 45687131617350976573274427865302588165004640325686632128358429183296898859041 else (if k < 17 then 14482908018290080179170330157312988232968289338156783182474719326562362262567 else 7689408283454390236954670128123701062088634063370743363405680774273012795648)) else (if k < 20 then (if k < 19 then 21395444534022509823975039417171549764095209587531417847255918514169450338 else 5887238137496194319541906813418817669916320545213738147388596582326404186221) else (if k < 21 then 19961907155542346950659696099030447492992262561999095704915638567006900322821 else 3182133001106369083958742455909172214316156671489922780275351098441488275208))) else (if k < 26 then (if k < 24 then (if k < 23 then 2713947214541790201646943896043439527868353899781629811605757369864613922818 else 12381818464270747251677819418336029747698943128229497369831432649049187849) else (if k < 25 then 27225415552068539488871877799530839718841243743393564916248305775424118653961 else 2796961097563000835491041457154860585510426937945742001103656542532781736208)) else (if k < 28 then (if k < 27 then 2731670280231376164864134244915430850646357695364295961691239755263475384337 else 2266906195773926230556610953299987552752868122867951476756927187345607761423) else (if k < 29 then 1357055876388867296119987454511561321139739193396129215729824488164841160704 else 2728191529841664100883680645780949771846477347719167769127169033325720503810))))) else (if k < 45 then (if k < 37 then (if k < 33 then (if k < 31 then 144991332018731655520776039725295549151043427950912780263281666763982337 else (if k < 32 then 4986042471356396587355630260881647151510130400418225310337425546552625071364 else 109950567364699199207157831194130843467511763217814480384208065396993)) else (if k < 35 then (if k < 34 then 60086738705518400544414610030998816999938801024187410856797717758484427056 else 5901276773264494608311259767168611792007633591997829432344247622361283694170) else (if k < 36 then 4541301000171132412368362234915255574213647983348417918869627582206770415392 else 19476756942206801609166758354192129946364691187846503915828498745027331584))) else (if k < 41 then (if k < 39 then (if k < 38 then 5459633592755022587679287041541422554417158138967640077537211126008997151605 else 3547525951359872534424497337520864137722932210683069956584407198175595016) else (if k < 40 then 3171497468538773215405439176040735651544290876656926502984948106043696093954 else 1388991524294296187580685214473424128793731977621327525344161895970169946149)) else (if k < 43 then (if k < 42 then 11311361896397745980802695833603050473823860231892076325764004888402686837504 else 489478762666690066024398837049349312427162630875090922223360385463466269709) else (if k < 44 then 1401248297033208037182550956497666998209788322772704373374264848841533888871 else 18103122146516884863125109636201055595521659003231064250892234545754546374916)))) else (if k < 52 then (if k < 48 then (if k < 46 then 1357290725007918142067469087368820423727799156399271755416051716862641311763 else (if k < 47 then 20806392438132622597223965497091471284079995228397190712840507808287624792323 else 8615884831903508136984380394587731265717395334616741435364065404066673463810)) else (if k < 50 then (if k < 49 then 12671828055645347008465307947853661853671601708506042894230917131775258722846 else 1809762125353859822426041141327041829359996552037996625242164649587022972934) else (if k < 51 then 1774665555511418286594444793856694342770730339755856946587273111339270406 else 452390277550938483039543587943596806932577277100618837001557351965751517450))) else (if k < 56 then (if k < 54 then (if k < 53 then 15901626426871207388951636858326487959001610778962650804376387786023110919 else 1814567141674939350228767645320196467763710242680812248205068389158819856385) else (if k < 55 then 6337680529637984618464653651328510481897630064491939755447104790693630551696 else 11187812975437404114642804770357606460897333136542450145274405737621949440)) else (if k < 58 then (if k < 57 then 904860357600383168120485608673406973060414999542045415401210768221460328454 else 70801376284665729179212373488199409751835540466677430432907357692749746201) else (if k < 59 then 14777106475580450024937723260373689842297304138596810740725903249113344 else 620198167190031080157085964))))))
  (packed >>> (8 * (i % 32))) % 256

private def indexAt (i : ℕ) : ℕ :=
  let k := i / 32
  let packed : ℕ := (if k < 95 then (if k < 47 then (if k < 23 then (if k < 11 then (if k < 5 then (if k < 2 then (if k < 1 then 76989925244515871368386993570744162392034386093620946968337283295014481038653059639576648771470092718384470865545 else 11701808349427218081762914611384574400090494020858805791407171006407659639123160901168858274436458665868998417096708) else (if k < 3 then 173165096727432271786291162566666935763713700354497898704608493457299070270828498908303420445380918136809033000036 else (if k < 4 then 144409543173573957927345514870056987627361704285940773705973540568190360107516958504856340428631091468383828668455 else 21140897008210895034273666300589184430370610195287174784051868434072219247521507427726845754603754379988148256))) else (if k < 8 then (if k < 6 then 91603010711491194527859656866006927298961029608818382978966894020263507919736497583387200288320652769822278217 else (if k < 7 then 86614284933850029716694299688761830608630134219863436419860371551528241024788243025812441559206095629999957169685 else 8676928202031163343375332921563843817533451392136485874770783648653317456554852249319565947819372842075439322701829)) else (if k < 9 then 67347038756501794613138284754285065651070721447060309977781867907420446525997878571656951828420832839964579270788 else (if k < 10 then 67396269843800401886602256322008491354046008502502534975936098134066406576017110728327797332790078903909965895666 else 147775142614750693643080740174860428200263195057409423961037510379071376948324750949434790764991576697539948749258)))) else (if k < 17 then (if k < 14 then (if k < 12 then 240542439880494611339231339308516609259747597989988673765135059411184562976317068220028753267660138595705627456136 else (if k < 13 then 529079689675154869213140233424013126586698495548925670767056999459108335416108207386484433327796429559771091177474 else 589301135735059232960146382271066705319799063379430765780924819942834761464963284181872650169910460727530963595373)) else (if k < 15 then 1097053593097782781567514028414564256018482003636911387493109635441950692727129627881377632442907905881240026218508 else (if k < 16 then 394566896630957333902717595152339406573619694712353957340822841873848630807930763042918491282709184863853250437152 else 301278100447075570438494879880577470868506941033241082831328564024823052710536580986916835369577047178571132047361))) else (if k < 20 then (if k < 18 then 281289674401841848109051561683840541227249278252624456781849431340922015180127167248532708718165069498407521921050 else (if k < 19 then 1115912408595195255198489455580667999938358259438708890599152503928918127343660474991381109602642564912944032927788 else 279385835398791245320265087786881657870233974515818301493799744940177599275449707312361941822216654560617883084665)) else (if k < 21 then 2346503662517034010077095483973166630718723314836439787241698255908239782001394951862135841490120064609762418695 else (if k < 22 then 464450134402661648462940517823621083138889432393288693540386244695374491669932730105353518825939660910644061921280 else 317478520747315138369602703821943458806655213331428686410835275161243870979660509028559433386313954295288182698018))))) else (if k < 35 then (if k < 29 then (if k < 26 then (if k < 24 then 17536600402649222270675946583058270410787254598639658324069395815210361339746884999005833643821802511313436292403210 else (if k < 25 then 299838624774226733730924173261913444172283231110493958660975926422617517620465080904623557600754682457905231314995 else 7310926166966295447015770089612834649875134420476328336483086620125288841019064347892585905126821653716991643562026)) else (if k < 27 then 1156326084637971916595525031598233080752602366783638890639079632658763985141757254880339231141273883250314396987619 else (if k < 28 then 644515439330292666304021370374807173400679650513983196486259355017200604846666441972356858704949523065698270745517 else 28873042947099279626091607646056250291214423209602216297873443965567493107346938533294291392909104834990872322087))) else (if k < 32 then (if k < 30 then 20903456912175194418399142217863849047076764455092277310161845098546434960946432101867190701379724151074045625950367 else (if k < 31 then 20500428815925801757174233628206821372634669515298450476256809204519701802429127634854692082991033142081062735878 else 3716542913944953085983862827927476841498432310703802629693378443715743596804557870443379383567395937083005045121441)) else (if k < 33 then 7455218482853553986306681774144618315220289298017578821348707048131742658483254402798878395413384381736668536864773 else (if k < 34 then 1792006100689313641484527491056237299592860510772385931773586698702566976738150162075805124325765598427057379496442 else 2734910736741962288561745438419885754776535479836925734238549881554390988696856089349059880212303760872467927179312)))) else (if k < 41 then (if k < 38 then (if k < 36 then 15748020791621706491121405027681918337222504270196223390208102496260247668785971731993960470231506871809434538102918 else (if k < 37 then 644519958829177601561055258728931688794290162429046788363296735139830603603679816769950694141279935204769392506093 else 8244427239084397788666397617283086896238220119988593041378023210867372458424677909618401406529880539892073545156356)) else (if k < 39 then 321106841256560518134545908239562114215105134639193146830976192422006421644751405945606097802958434757140172427458 else (if k < 40 then 1317931643646512151256415200937748291584852332237883334812596767637579650283664886882661923973254327527479485161750 else 18471239016110644707421556424291090877402538218650449297253201355526232963192285717595199582652092123483967907178225))) else (if k < 44 then (if k < 42 then 18519554849498923101661312118083481137560217528348045952267072892844179425273048508230540901238791006846256710451205 else (if k < 43 then 14518424524661022721405905070315631941335898357241907065303706755628422306913644783645720251052491396118525956 else 1309899990208433176860562784510628833114054179014369764042004923302198449917990672871041105697649152971347323617283)) else (if k < 45 then 2068955674328191860987635364366068451069764384825680873350761807670860497730874459077120152367749927153480427149215 else (if k < 46 then 11528537585711918908237708159264516722223449331574451896277796562189671971267325763455701059142670841487641957158944 else 1501703999752160465480776698202243915706093905507395023891633569030193210643156097773962514572879277202812455415817)))))) else (if k < 71 then (if k < 59 then (if k < 53 then (if k < 50 then (if k < 48 then 6782025002078439612371715500600166886825139672799530748680429856842304803328244553047787751754239585542687659622433 else (if k < 49 then 442552597904175401355897937987227846815581138553348374648324885110112700817573736232614050158221570852633165520930 else 289138621298178366304596257524325257088824346877858593347951861601739942230665097923383822993152553547683176906752)) else (if k < 51 then 8840665831371171488720778440780312124033957162121977376841865444702589463325264590671051991949070832192037574939877 else (if k < 52 then 22337093447023440209833310912736300952674287900188499078092972592485755863639050960981757594130183660982670278660 else 134806892399208478129131269376774187458462074534084915336988543663261230955529651425664016264771644736830628446273))) else (if k < 56 then (if k < 54 then 10150422257670958000986101135938817411793075238638671209292459109519380297646938487527698843309805255466474827776 else (if k < 55 then 79271303433963148823109941418034377733558830716662118297966917481650673596769740265971642726174352244944071118861 else 552533129945782862409079009227011662908461232926300118203287783387878709037867532878125447249967266573452430935991)) else (if k < 57 then 994736981370194653460222732383202307409695477864204654235982150177781349304238691328782359915788016717995875857460 else (if k < 58 then 1087058167793516638670561758466125051725536194668910329694259437933196447166165030298775183912817044988660379987988 else 9302455135610773892610030562968042336784907273864499437162270074752512898108584443120142662380491905186092325810207)))) else (if k < 65 then (if k < 62 then (if k < 60 then 29100841683839738243524112756447843451042132866788808229192136809137533918576667101162395580283365557392029799610 else (if k < 61 then 153928183195985948414969674710254600719687450344797847101577388500065474273029419229527703126148573430462567788601 else 176744296100858981818534856233850558902085365059737859314136812650736426572169307680613615470151118784121454837760)) else (if k < 63 then 16950044811854506757736344151969503432084831058725355728779866806915223735246613894766390342437783016502765417725972 else (if k < 64 then 942874094887458386384194459719043812863712646461822619446467397082761806636739532410030098594277423318230730420255 else 1695758375757667156543787278880762449275996775802244698189563810190228496821420393015010906644987628247428855398452))) else (if k < 68 then (if k < 66 then 4117920666256740933924460888059487056171798523787185548063479666531015271769643973966035495755261955899597051764736 else (if k < 67 then 4906032654608812167273132031930546767993265391221227019707030668169544064133683356106918296635775335429800928137413 else 10748350309080404336050438260504129665351533263297966965136596275001769971902580635144358910873988790179703845742641)) else (if k < 69 then 2222200396907170803308921494530656972439017629106600737899091677119292672114235820126634073178807689343186818777096 else (if k < 70 then 1004129355180193404567302421491544237018742961413244806359576639437991346157136412662943998010790083683800129417503 else 144376765370534369697270878789184676303707049261501679316662551617899109944162704653578623204341980126521673708066))))) else (if k < 83 then (if k < 77 then (if k < 74 then (if k < 72 then 4502436696024160421407417802974411771786333365779063556548964921535422134901203786707893090222702818455514765066294 else (if k < 73 then 230909235390752442269731996563606586612508395881609261774330608009854014765652480158645321961478827318022085017612 else 303981461720287276322578625682433599015995662432809096582094487977726023276808505239269761369849185480144605188)) else (if k < 75 then 17315982958335729151985216007390712543318546816769493093264497784353054679948431874012942758937139176932177934200917 else (if k < 76 then 10225623789958772887595425601070505339637854941745628609917402347719636554500795459448335933251204068326197448753 else 6189306863834088533991967824441345052203850852056180433845008758247878472121181010181951580676759820650419268997268))) else (if k < 80 then (if k < 78 then 10283502381355618649171881636913118179995128592704037540757902458445647465105339504990366051385613316689784111265064 else (if k < 79 then 67367957916122260497436325090920651957646390405876012307960809223004086588921772442959645590515167451818911249242 else 19653679966965880420195504103204626231913894529244870716244565536850714892135451045316595485213539980446141078265862)) else (if k < 81 then 1789270787085596852760640655143488015946777152719148437741632676887702780954417430480538307360066141990621269738182 else (if k < 82 then 3068662107116764886171377275404529832487616562231021859515604480506303199995106704153533822346343555428679675564197 else 15152472658952845935505390242696423870679010147744155106518662203776746166423604773431828873460577455031287550050345)))) else (if k < 89 then (if k < 86 then (if k < 84 then 1404505981313324784615454686938865141517192922147537895958462292124667048782269652661712867761816946660110705479721 else (if k < 85 then 1789650857149474000372175918106057591040216778249979071843052493243244994978486811914111915949368980682078494978048 else 2039420447972660644583397582581780005314655994070266102959397388238152878091912104301531375136732093257927264043008)) else (if k < 87 then 2848788462198819113747109835674800633121520739089668436978202465522158612879331301426817627616730488734437109857 else (if k < 88 then 1156630075289494058393845619863410195034588515863725394166475141223388198374949682603814052131822035584442001523089 else 1856616855687017471105948158046108858092441361219678776953179350924205693889490066454414474984300909047538093594699))) else (if k < 92 then (if k < 90 then 1270016694963655680433515210720730912541588000924754725495932457506042722812092566115904939954652081243404944808014 else (if k < 91 then 115463748127030738928203493480212747992078005716111421642302384431814198934231113196573453951741961769681249075233 else 20634649763477569913258064576420674659383527404728873494200187508733445257628459514164558459666922742924663565533338)) else (if k < 93 then 432883407306990984364390484350475667116358511626004870819177571421956940127310416475943804308124877723082189439204 else (if k < 94 then 3057815634339157724298791008540661416013267344713504448961229986795149278610587550388427645095665722047045345280 else 6580282845127831138146458461471638069080764171412142766498937316335655162070473388577599124630065389911775054594061))))))) else (if k < 142 then (if k < 118 then (if k < 106 then (if k < 100 then (if k < 97 then (if k < 96 then 788816740606805331693760619573531042579321815561817920389858364320906483828123433322304070534183476466672133403893 else 2809061268846309673826610737635711187390490478253645601038347578426861465487718576784684541421899464588497659163663) else (if k < 98 then 1337335308026915259549623528584898946560548620013993959532305822895772897144430641502985152988008267931926763958843 else (if k < 99 then 20462091139493867444660863644793964100289776751088044105645605733191057622394052942435246360561709210400881101272307 else 197323470732182004160317590121240276202339886061102799267763215731354874427493488808662263178170610368732292907))) else (if k < 103 then (if k < 101 then 107542390352374122925447598898421192865437374349144194458095226402607143254790362758424734035805133467533925711942 else (if k < 102 then 125192285887076261751245984557573439955700324566059590795354625037288334748109247041897065289449075475556543770627 else 310479678106789799548359356611265454674429943560536054755161156865568371905026440548357964909138853950057804998306)) else (if k < 104 then 2126067554574198504141743982418533913782310669969213595911784053365889062987600343204035672341202360975031946973255 else (if k < 105 then 19907331962851251062441649577739863719446522462973147476120597452969285068049632946276935656625404624614510063484935 else 11026429246487317522640162430638464280101208796557359991487315378341029379366264962563312035710839790540650355941385)))) else (if k < 112 then (if k < 109 then (if k < 107 then 2004037222744757138001022476663749202595538237116319424489478280740792296852822719383585579689724168400115668615168 else (if k < 108 then 3024690356378818385519500875422426894966208716420185241471460900101677786773624933474699711195819470754963717456658 else 1144743066831977195275090801038029925175484871309928641435006822417117237600675019801678971141252670760965141782612)) else (if k < 110 then 72807689459108405936519867795583274765107913884649458889544109806308207294342108884577130607444032564583690380 else (if k < 111 then 327354763762451227116070984249810495064921597181128205617506806120592543530590962961403099964354826519562659424047 else 8017251497994434889397961934835266795258240262899892287452134259350385556686746208741981338598405735582780038537276))) else (if k < 115 then (if k < 113 then 1626210738787058602455727228570412036519015828649941666037207610610895987982104799786227615733118154465492554752087 else (if k < 114 then 158519701004029355419051802738571905416003263380248087322933473522451171578281933419806340405862992971582469808266 else 2599837212513152737585645881102274661462469447981690173971138283034738325647327295544167381464148444306303586454)) else (if k < 116 then 3225201984835410995120680833862408091684054809210667096234595669256081949366654142305887497396077090438624553216054 else (if k < 117 then 300524386283981560379888263088348034397264829609482793969582838905932515889278391312475062479878219944488773615617 else 644653864623672667512746107093179563497813935825460331720840505331373306976404517032995482053147737693635456602119))))) else (if k < 130 then (if k < 124 then (if k < 121 then (if k < 119 then 38506755847574232048251673311995375385633767134434556775352055113862405140302799472315939543692276938812580082156 else (if k < 120 then 413667597102267118917529405864365490052325265119446704758892076171037888149874013523661465584514336561466607453547 else 11139670589290021394982591823994376233940037309783660988314467679148537478440638421998874995512251682417539291381764)) else (if k < 122 then 163756852256877033409415116374683240841410397644329092480905049706026518814722341188319613309029873655480337027987 else (if k < 123 then 434454590869736361850138378773132793394194036608892433068530596179125872792749373111839794292482271728525356630901 else 17567775926580474917208119950528512752746983264481816358680842654748346185960418914190334293175246109528170801755371))) else (if k < 127 then (if k < 125 then 193214598285228038853262586890846229512204159912683816729378118153060200511948388934995463916788902540798469113652 else (if k < 126 then 1077469661894617404533922455029135919695072860459119431669402510129649162754473444594086051515465957059247538016407 else 356208372696100615879917761097869162814616673670568489068819317899436734632202757524153223349458508529440290193408)) else (if k < 128 then 1087213335813673332293880576325927638200935143000489533149993328221978943837412900864229002736941225349988127006845 else (if k < 129 then 3589139430480957302544137355337136614651080656520051368531247246145131591421172354717303801827184074799477933629515 else 67359491298891806427258211604682179425078209884343411526593726675325413358495037302290755751934057334999875584173)))) else (if k < 136 then (if k < 133 then (if k < 131 then 1077398815732445216052991243111402440060179710310945115184538520812243398950298534775519840476500144744165252530249 else (if k < 132 then 11861405907464458212992952861506028330105826324575189082199403801832789058365878997622105095973489591402233629507616 else 596426480155951223782296831361983741095919984311744679953760038473458935962658287572366148759058950557641312602167)) else (if k < 134 then 9523488237979834820521237932211924800489658984387114206038896531869064349838165131779055201152190398209950962331663 else (if k < 135 then 7705808644983368789861199573825144170107100697215889185167407518002447007710148992672084404709367970689527209525292 else 13563709449136078775018137827384573253325468227628903761613577209657468084704074847180821890434151304912898087327121))) else (if k < 139 then (if k < 137 then 168498575723386832832914727232187140860096518577969808593281343474052553046893554547897159934135346338526172136158 else (if k < 138 then 413663657868045069681192136199678405128048201003407499044467147872940758538287866353603138556360270642002466095151 else 1896703010479586499011934962269928808409148870652206170006245300833863927810202934967724547553619890393215472848928)) else (if k < 140 then 6811137515295122656312391576428099351843898712356429833595325538322713292076459084420256234504550163851018960977939 else (if k < 141 then 432996932054301081343634446413400555783274489010590385389021455351927494009591532934668871922789300163237008905478 else 4763295287241683362489153887868051271247541569625090236699872351225322802946946346698091534883569219813983695929734)))))) else (if k < 166 then (if k < 154 then (if k < 148 then (if k < 145 then (if k < 143 then 529082177551418147919324868698007391190998188471369050545679664101598034175205989719122667776182909125105083754431 else (if k < 144 then 6871304891367364983240765659714345392365909315652998332102198541600867819233398442620348345531029584028386060963857 else 12630734494994538768710165537602974721504992643648130043293727619668503170051602344303622146784793974590073645188193)) else (if k < 146 then 1521315438590832355702535723183107642069934997323112441530223431934110062971578826289430502064782561173302761498513 else (if k < 147 then 11909212840276224356257434092455040576917034974630094220380965908835281078558153098411335924698207284707414277517346 else 10524247781648953893431870884363539819266814881787157245611102569131003568551087607272087342331320391238322502152903))) else (if k < 151 then (if k < 149 then 13217400416914119036529851510105326061915944337448910060041520534250766389737089595679120780207125511896430568321115 else (if k < 150 then 10496764637824501944885044485948528961429015637915444438676805938541441632356296837244323853877641356318138487596704 else 759988648699866519810177575922631818279125944208466727326639689102912229129149392352931476699158506300059519436620)) else (if k < 152 then 2049894892147108337491474568159473628064128284438380501317536452659984743480701391029350422493371354195212294488193 else (if k < 153 then 144295140335643356179601700290090499855053578385240955104155230036238035377830588366857328610568885792278552211861 else 5935314328139968863621428248520446599202583026400697787684162044976712709739372103030921675544200098376628700266588)))) else (if k < 160 then (if k < 157 then (if k < 155 then 298375342918345501688339235440637107137797001414925202109686787052925148924172526247806518516988410847785946482353 else (if k < 156 then 3309354890563295491635149676813730299680838411080152840977439502641432417964987871509203812962506605462616329420843 else 19239260838304136901526664532313816497112994187283214504290958517790463425961902863408082595567309050128861386612904)) else (if k < 158 then 1346856501496698074132940327999744551210260614966898423814211835218445881167025704871747677634135170565822237733342 else (if k < 159 then 4091608396801222230122517248196486406949176893174266336815078762982976199594802874007476320850650334674607213502475 else 7497274579348239816020004941435568546991631924420396366058427589419431761016153691721361050790837729652650700059846))) else (if k < 163 then (if k < 161 then 145657291821622564481524537360166882587552437113508839681388951702565304416760915527527490790326781361864582326 else (if k < 162 then 9725807364855390520941808599677006590964074863865929657291606551041313986567230921358350784572724946712438542631 else 491615917300149272370953172062923784293612381642162941192155321800778835074739746341888404853363517031191657883371)) else (if k < 164 then 904245271439232664294878458787038481002437695957331274275786883447094983477067121473605323830131715460518350180352 else (if k < 165 then 513377338127895032456702119054521497026491686834586292290644662411094649778637831251722530029451155740143103631737 else 3684764673592512632535409282226564719134403330474663926206874631181214275458989086783240545894958014346375811176138))))) else (if k < 178 then (if k < 172 then (if k < 169 then (if k < 167 then 4774627808475695049761085048759481512212895164273364900534960735113483537425506177250233523038248890704213370422850 else (if k < 168 then 11774434891281901855926845544942840249488614273732959933989860583711539054050089833260558439261641788279651150645101 else 15708884908587301186153799151937160040508102084480811205537630350483367648889892250661475629753791086014489184833536)) else (if k < 170 then 990821939507395173982602207228461423658475595595203362276566551579934458721521434925283906413585315297333575893080 else (if k < 171 then 5427722056445652620557360048904535046076105999571840425461174286333983001370813704809291226101727351357974282072114 else 20152894359754070354152381521910536822141702413294937953170235981771947714589090620420846982781061114131975766020))) else (if k < 175 then (if k < 173 then 3578573341556104523318951008933590408004223043447926922767257809423663155295772942655142715264512681705268863107195 else (if k < 174 then 2135778716604408478771742109977019923047417495304584268986651862503031535383100510503996175013294709345986052440072 else 1250592989753348376088348452712330242520646148074059465407284845914626339365614088448408204795204215526948996892035)) else (if k < 176 then 3703595461816266095156744466466474969605144179836200986043978899789077655709409315670100157919211062210665750032547 else (if k < 177 then 105942950292525801374394812330265355584161748529252886831090457959004224439582303746218273939704161970334038615771 else 260963714540243110893089653875746796633601442730733159411348514583558921740433971309279750432006701395682269478955)))) else (if k < 184 then (if k < 181 then (if k < 179 then 8523126443427980348448552937760099110521283121350799824400736280431122526888620916246405477863095640567684538599527 else (if k < 180 then 6014882945678120141846238007366564775755349593753740872889889950218542095168849156301617564939241829861034562054174 else 7214722815596554516499881945626081736954336217657310826436062714671686808342680696889542501955722876000047980439316)) else (if k < 182 then 30425390949752868894234816635427441809495598629099890247794063693891954766690654120326629121134472663050626271296 else (if k < 183 then 1669060141400165792968903595515681852138163612407304023062374184610027629414985969185756682657865447983199851466762 else 359331029768676740606160194701064433813639028579669630998947184980432920711504434539979007772202531719158612685))) else (if k < 187 then (if k < 185 then 17863738258054882984131045525901285365935572628097585428380361743623178945757518221744837207058922207193567138574336 else (if k < 186 then 17029108503161932510503245706225811350045292656601401287369802384679289150522431683234746498704015583870194810934865 else 271646526952645445359637589623255516914794684132068848624537594430715453250246167017488496744872352229754434334725)) else (if k < 188 then 144294475216787820809238243090466144491759268677587505489202282598873357163170483648893960680306363089225434845195 else (if k < 189 then 5377544859460723971429719227814702332358481150296978085215131761318679619505255200049290285036448393506725858189350 else 450597192879947147864089320704170293458917933108064374007387496053295703579750195753488402))))))))
  (packed >>> (12 * (i % 32))) % 4096

private def factorAt (i : ℕ) : ℕ :=
  let k := i / 32
  let packed : ℕ := (if k < 34 then (if k < 17 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 24898049920678806108975032255561731417511717070763851687439518843016001661183599758231426587762002328610075832172234553564494935879599614897233877498365179979488578587889268789401969531733610816589763120105455058275204105063137815526493921215807833513361848444468597010055035892280029229555649669193733473566720 else 43054750584839131220719803341338254995928371919991841382835133631138807839524968240122945183263200328206225944254877208839153241999549980817797098572240424556811794795845362481175607048318365231565514054141258897510291445870874644027832851076672992894887756308591246100461507976253597450810541338329535716786457) else (if k < 3 then 61391220562632183240645743059502682159010471789832247572183705403880626224189822279835799010784231809000180950040422451514662304133355761585406991475169555274011826982698672591071680450912865576554036707579634866760598635790783417932306396623885663304118994397741064138809586267855374021644694419539171244769767 else 82603999556456075542777088428314723151563756520939467500961147005408547289753387186725697275636606033640713386822008480566579701712014965213741857775602948840572815306313397897361692404994460694660310391230034777425665096395214165016531622568493927748116532284506750519963232109801138642480257597580336848437939)) else (if k < 6 then (if k < 5 then 101479777474728750237505926487331251547105089397460774713321688844217768551549471561226308000965742407488259113629763419916538913782242142558830777640433911442987557767651834647721891672292220595490017164064335128338597134457184869899374546542810315581028519783183797518800543254508784597802499714177733266244513 else 124130710976609918485713060905699190876196648180352768600377685767394307933016435039237160175713846472187573360560766691910359892605886814064566364938508173280738315961881649281313722678617479620073307907692426279429553163400022325112739652658300076725056971096509836630526675645805631038105969169016317953442943) else (if k < 7 then 144444643402939869126522560671273630470249399673429029554204685864394162547686319050470582744516229595139822310768453164924938132045007422910071709798831246999682483382840954769688325121568024422759363874667275283649353777375443172982205077837025629860494048447034817433950601238704860972044895533945948437742967 else 167814654158870603250241951084017982074552274399799502029898100386673961597904452642402250199363807194399529317222457619009183971674418098743015752657041565666915552210590239655301589153276379600937521068206054251648723289858648473005221547552926357671242708698687422112052646010397360044636100052760410590283337))) else (if k < 12 then (if k < 10 then (if k < 9 then 191364434228203857354814899180913508573483759870857577710519635717178719932442929006043245768716253072240477196141688543385375865276033753323353898755646293024730656669579393962767024595144700213343634285258700610931801370409453421316057301063417007555413867686762038908332527010201671668864359630246586727008079 else 214734444984239230990979186796753402328520152563105077979291025105810461651951029335216259517050183312075535925982949371666904839503949096197072848051509840050545638081037421511587491757809899404708077770952433139716179124718373092357380056064069746583182759394816395671811372096477075077658103438426451042371667) else (if k < 11 then 240621226129270198020336080703224645171997148310134986245780209538144547050092784914787924233323233954189058497185732034898928462170623843343448521853787260582599256310267813695630561092916812725893817102957701547642367488904242028226622600126513348798013962553188320347096983285796731192866485960911532282874201 else 266328237960794005556428628321492758104461241845219402412279506647090571922109612551571011007577955995033263511706832844957206917998742849157765212794901075732752953567281383568471962177973948110492176768443461344414151944324928647622816716187170451102418726848821006204239064321627600955038832674315924936854139)) else (if k < 14 then (if k < 13 then 299226022332499553310486896254986692207331314635667359396961974635687513804021450789541169889615430457365211104087603498732368901131775343956104433778926396504172436586806875945438386849894049211325500990900995889980322799348773356904094633584086837123606924633371781658225858202438020169122580956974976549784473 else 327449804553165449557202215233729881368407406794066798537286406276808258584705374727413628979984997534566845547333668303169209068438481947021208976359263028405456856671474547485352047275711645951837365286327836671617914005556136486427681256765553237512546979455165427733468683395230026335962043040190077249522947) else (if k < 15 then 361246435492574217997445323563109806135104231033565091735375044740784787789134870417816323721955291528194777560996963919227407887859879830271165923008031164071091635686195057962483865053568956326082657720562402680339111174290803798240866863780713868389641762946041153730250541917446716787933299740770794163146315 else (if k < 16 then 399177760642459303660279873729421909019693557997258787343253466263977501923081474303029921834411423391723390599961441109065798443345798402322319065622980762073513176717622917560590863428785411751118992854079435502465845751903776373351909501895280894455074919904253895321900040916939261856298520604642374406115253 else 443221242451776163216300797394362404382411704603473986473151180472378914575780967767658828903506440601372013159986443931400771111161039032800523687111126712905754913546769119507148078367651911406245839508397547301011472488057508448137867523113959512319013224326090214953925001229279947809418675011333698768343391))))) else (if k < 25 then (if k < 21 then (if k < 19 then (if k < 18 then 480972798288363368410731559736622305514912298180395191421156188481623309337888746914283097445242593415602452480563093396981149698392590134537864975075464314975608146276668930343873833782540873220994787153348022146506744064166267234483816937525248385307771866476906236503264246287151804243316255448800602968036165 else 520522047259854745317850095522884379235429619785045085410449561913213058604195637813460595497680819714185155357959511898588185479713512343481699450568093199170978500376175897230410925876114907373032961277387305094441155104471030609351960325818277125560000457534300559009306070451579114098527656536757989028140293) else (if k < 20 then 557194987215419921455222740832607794138261451705135232444738577738348674817959942986384716088669161273846174627037050730511313819077850187216114355827733272998343629268452779203293707279090537821577261988140872547116377730200579561724211865518870973165175696686174749144265793074758408332402362364059139000243887 else 605552932548824897239527295526255218918693177716931499112174275789506589196646970977625699012704527467648006402836283120940800499348557522567736241121507612827709404021108991190327651416127949669990892923257490297598923051414145557365129831434571568424677561011209339032086968774793437120821240830217927169939515)) else (if k < 23 then (if k < 22 then 656966956211788800701810072227386503462946513625527992507867841202990947060873145232408253545530797291552435106948081788499328075224070035437055606203734311491368163237476311588877755950458771424496418122086517447862257897886429969966358241121768671113985169207153327713233049339944413141312000304340612587461225 else 705864209485547831746017757217209577135938042402922849501380650328422326328107593063753231099831317324005661246405742906522592718901301197249745635370355062601162093491932274871679049597842592222967721593291393960841403370151837756072931597197196275304536069954801766644604680352944104826968860116438651370478745) else (if k < 24 then 769682315780631307658067437587874014279299262212515657313703230084049239875815445285221126236190006171464825288516578753947538911061687869339573215149324533403457856684210156156229493877440625425100173089446807519987713663701110938906827499232156758751822471020280947415332722748662223039482102094245811799989953 else 821276108757416289150924888901462584425530544752685568344695956038959317073510806398871014205752798237964545916260241419156133981418758584291597334706181633030560982838302627219114454132421707704333453299142172391639749994741907786124031709059303001791476303289632265235946577509877268485901099597960497818771845))) else (if k < 29 then (if k < 27 then (if k < 26 then 907026071300247655825740329547176017533357146786015868594512481819104760516903477174324026381668820664492014373893455092402802152852470737953370421637063894417287651732001507668418746592559909553907004162289193443272288147913087306682101903654087041457692753475651239755488379380879707424357626529567518090077125 else 986843646497112552295628984487696606598072845571586047144025437190034559277117391501888762294710635487519891626822999243957359598455792990972085030017337436034603517058313443119793195916237323860844926375187127778741313048636727179865040516926604323608465652555939153008591087720002637069510957818922778239182719) else (if k < 28 then 1058751371900394907649076209352625966805766410082616807973592108078952885626564889058319528280971027013345152237521484467469111674082944050081616712658911122247132223114759421616677604490997502116876208506824492521659710456330441125951102806949247740407936050230023035127379990959403809698699602552670261086268145 else 1183870814100687294175708950775677237953374068751641834603938175111865636386026106127575845248452765842387565774608686330603015579964738194499630139130949870465464309886671248264456249320371495757658124080943852511609744123754595583415961171304669463256140344534122746722819860524327332911201931173195260127882803)) else (if k < 31 then (if k < 30 then 1278249703692008811844341073590478643188372329706660175988219109821036305687109904198610522953341820382744575161872901066421386269103776281013635692346967358643414383171985764559492578667474842207719176234937919338516990222429045237615278425370167791420264337872269936425952268262124270517819828054975115547390841 else 1414514843331042616907012456190458063256464620988839710193033365497941643710825582721345712718939827765310985443388647570245934401331613581211786511949085695635012910174813321112310900287138459279023517634032121522669918313912796737740128974891696854641244199081137903257104997860014276353704531568311674404354123) else (if k < 32 then 1513927273700334393459777136010699078407600565682281586757588780480423420628286165901957615881612407122035242340938260064210349667677554851733166687552096996719260496816975594043924899529835973769151191891886744742935828828735010411490568926172797923512465685191554963255374220881553200813182508268558608865705367 else (if k < 33 then 1616935090339832143584976520882903848317256576909141013458949390807612983120688495802911167083284353128344791839696426257617623208045198944071637076492267282683813198907607443753364368423566817486572711750136990048962823345844653670517532490389625081440861826310585700075492323180161737052011749537849158775357959 else 1749964382335067384889524942301834835123353292109417924688773879961756510364741470667384348259635181152062602123507693033297388408654269345569273727074572115119424416514885057149058829575794278874843668134116579619094438467543773391388942157088808761384154045141728223784374277889765765662469789723319854855898765)))))) else (if k < 51 then (if k < 42 then (if k < 38 then (if k < 36 then (if k < 35 then 1884252059525250372794153488897366778316570803775284061502332919143914246728283344567150764586735994423232217458049251773588121247236983054491608644698481688410470936686849870282728052838811310421751650238066313979259527892930238629973380842829655220684872243107915356399439862026992078459331743776927259803274493 else 2075167070469016638536182107214515997633319600076346819576475535041475519507638278747030549124759395381116181793218045379034578687552497990250103489885980399566041756660758065847323743383909287259510280704709616209596812592963759886332823793894009596902042907639244130605121056093509684560545002139746417917317621) else (if k < 37 then 2299159635099376853089730456650549715944761657580923384124811020871582232323754031296450928592188942171758329167471595153836604524563800168201424781908505053285889659755821153660247078124385722890051431167632128766005209116718137789610827819092425295575359769790149175096460579465271354599278141469012880162577029 else 2553533213712216815076626823158001739148804819125768075949291462379906473186038342940319361717819678920824027135137319561674679988576956581781589077612354546715458459478869812884044392738351233768229566048091816149275273137699570026694786908248268624223275005064553819339293736568851019184766759296774272515597315)) else (if k < 40 then (if k < 39 then 2844220193653084436651998913001646328641059069731418274840531109229865685902618549876643778870569212728976923576310544928381856365606720224033483237698710669943246533379694927824100735835614722403485124705170426990985423185882582295701747848241901570186263227804295553207249160704216057281413026426673336055525263 else 3116570703615991582988344524993696132577884290372414935762219292108102201292094552837794374438750210291776939300676029362275321620507170099487355664199609880211762349206340477634665260251056228138332150022883324884546808591248584850793474778100765261638119382047719914223379616866997019831050486987202178549054419) else (if k < 41 then 3626216707408600395256600181034004983424286252879349557698172363348555254140463003130856715297971785738117978150788128127631639081688408320739350956471130755011028494804660566506754466488789735846627489596063514594108424311214831811575944103626099125082481646321094220214993705672799147550985321014986913240614825 else 4003732265774598014615537140037487354443989630796265529140128059271997186793268009391161128536168260687189315226734276124223164831813994063422252655064631273097222296237525953079757909210920966596891846220515471493413890254251842427555635236034648067830921888338313715374202125158469808519110706074466090607484475))) else (if k < 46 then (if k < 44 then (if k < 43 then 4431942770544194284330257133425119526142123523987244332440034109847359135740567209430193942315460594293222714964612676322970787514956876085176707030182442298519178545730200314180616781629789772567358948499343446068105506518525748155790767690049274154527897932005563644979609205185261845400310220858363541987569241 else 4857097196989651953110251000021668209655261046548993013650065443145985164502027641732924741615567168006841706727991255462601486232591219904009564496759100893901712199368209168010777503268241833916295122082747103548007352102945955818626190866903704414445057845327545572831988270055917793349141514581913126951764245) else (if k < 45 then 5540759896260288484421743983535285953505946700228667550247333192011862591462601195161268456553667003728337384717627394733519699787859125401317833926922103810727189054070753251101468041917403227193690739495408367296481740921675622350056334357873770926050452473448533108359494033962315270469364389180077304461710567 else 6208602895939574353003225772783887216880031342938789130275235349837716200529108084476674542373500335010309302542694953811674484609602911506056229286320678399116777652640391651074868276462366937309256698219321108133772017562161430988164020062079927748806542838351961646609380110164064881028210494825388073214341517)) else (if k < 48 then (if k < 47 then 7077248218806357375555113250588461137282059152371394554224580849728706533157931175519524125849675773114489098282771998663584185417192946262718731914189540024662551848032176267090572613779108017985905482027149745947364383320309079660286488032444290302071232102258905779890419271663528184145872363259218131429691143 else 8181211573048884838675337909061737368855579075471108438658389210904873236848376387149254275476376501587325448812551602384668904721693808738742168137774153636210241583074292262420337960062280267628286120297975256924245864122757127412660161105097464640965550080260180067983496126047881569483898089959547659641502585) else (if k < 49 then 9845695646806568178558073122962695223723680231949130575902381015843789469882815063866969035132419561694355734772922454804196649404583023359786710985960013757974291513249797205493847133487038769594252340841821312451920603125143765217374152584789173629693411323213038603874101672869702568718330941652330030716511529 else (if k < 50 then 11367982193581448672933558987794094662706711683009243940955164424561881800081197995598671240249235415848911973219719710114589455277675695688212261703335555171454931990256234292548206278525204922992582986301450197360944240736544202192384009911551301354706464463022447411575579923868972757413486213173822073767833985 else 12787980000988125574707850199628304551573416051661184105431160555228091690216292005815388095075596997615506676969600342912060836666421910548120576262772184967496003682224814411166215828807436355645641871112555649346262211775055176616252841755287047394716882152457649878240844853989205318976522574132973645550710997))))) else (if k < 60 then (if k < 55 then (if k < 53 then (if k < 52 then 14539831961114997206373331010495867460278435598117057016315980433476705239192835893969556833500618778064715447098216285804225166092901139255511735900332150524861374947835098774519215114814003827797900339823655513464626242240551110878236253738727091025060620790609725524845786966991978495822188404924992401824689269 else 17629886690952896050855069272881765352423741906892864856353352292118544416416646970796425074697934822673712932596770629440419206918905535258050986947558970919779013983554879315399997134891997024015338791072791049609412185745265818295276300327920975744560185958658760324071473152744143548116737683102284049851513183) else (if k < 54 then 20768119596879733861930858453729323690866456249880871471399503577097420825188220056312079166765618111443893681368896098805513350932968809977483494246839347385580030778886154214016531519727428275155788239398948465156759684806078294583264909385635445315684963744297550900647532305242254796321172994841627913097511843 else 24593610588308844053605569164422375942049701106193344589568883708290268658386084436465101703984497507067712914408145682491938697423720767476820724987812231001490095465037704690590948784192805126671014844382312454495940087249081917148702981530550632030921294783522637688481622050264054794283683164623594237800450777)) else (if k < 57 then (if k < 56 then 29149684069808678498130291156549162777085115035857289434824293299390373310451036930062823790082328822935387681543231625870910435765362377435201124358648826282713554916368897731529361209756497182211013073386132749689622054761150156281584748518685987606374640811185039576101257403672850226148150383236885758968350085 else 35992423219170959697519827589014935222532377857819060412095922141485332502724312767117735599798813339355490185677780836662951500716590568883401604770974185191304869743751348269954193068472875818716861698105830543598970753098848545867582937481440017348620223148402980677989143420097602538913553412982656302695379787) else (if k < 58 then 43558913624672485813849635416518495597991013742578872861406310608954869328322630125581484578831853121117779948877150311646919040313959001748528004913041385436102474795184150569153804271054865048435160514885171505548885781537032496249819961583086878968876411291598302258624929766511195085022146323654890167481015471 else (if k < 59 then 53820865116926291043295295532147270328656071080950883893600861207893118281394252131057504307734947640899542943020198384402828334529532100188715419903295935833125478671803072731995562602985766630714337083682792965891153212664512142144583352155798317671565776154684825307928602067198308329435128710294464781928064749 else 66595272534640719040413793721739514033933285184380553315174752265806104804790407218710702409251513932126929336974714478013872159497196537427123065137638452738296524967940074614435385158278742171069186102092052336832002085349146730223267546662380349814593497261861075550507452189500996483262873564460687604759210747)))) else (if k < 64 then (if k < 62 then (if k < 61 then 90501355383529642721033490304223037585060741759180670317511766947032762990528472546455441512418109065680221851893019540183396680381558953757163801578917960335783975602097557483315737571176134003670534000145350462537494479293610409219120481035507102647682267321037428617966486315189679213275517245481705379126268921 else 126086870761526103751390139160509450985704507573871138652049721593713417296351841641825034618578784447773939284349701445104082001716713672578063214666135461288034931837140923770540770222071927606757786315443940007913591069114748827951431087429251511266278861492873363311303202982329739593489446565826062420305477935) else (if k < 63 then 177854141125549552686131440727582681766424985604890298448657379105132631712765821722435335877230928557732518252850581976339065913342639279254290735291784219894776622958707113495090493899645769426459373702422333672363339443191877411008697069323259465006674730802444737143595100230405620952320693753432636393572905097 else 252823337936945603329034008783368492173420753124043509049142019024072786853196648664857902533757403855750510151101887883233009825046774381803043237898710525778641392199074666341789157963582344381952356386466201976602155572658032274612093505965333231161646996667192062312634265628548859178356831805751846038277136725)) else (if k < 66 then (if k < 65 then 382259400894293974027466189301107912934677252861248273896747914833355314868317469108352409897180644937651269021064920673930847086897706753413640795289622984396248143437302930687978174990031315020505963609269409418882319774729415249397686849979112256001697558730578150168929111160050398875561203863177618470843645155 else 638912813939985400367080492749808473271362625587037860243024989567441244306346417834592087723146897560880721738083763329263091269276498781220365130475652855976836126401712563126667408796985620368938626293901883794849382665288444855032908204029663871102138850540822292033057758323802543398759744454020997396589253831) else (if k < 67 then 1172416003319751281783336963125923715476891627230241645015779487975031810262620754462247431982226853863856049927959111351944138801219102032588633901262490549271807788590560433226985766873526058749372919888670398859351197520707637444248214580425653081685309860757336630250234624097293436666337932165244299617192059217 else (if k < 68 then 6033793507606717878751229160639986173781783283995811374473636692898525816121097001917253113701008444187529430529489317257432803462272042786156825935713386741086954544631052783868423391057648802496060236535846997767544938544158267495800243526581035011385408482375526256472402678810137672615557534414089242858881362191 else 175660284541789335240643186369737271893051294969143247424885851466632642927452923298216837)))))))
  (packed >>> (33 * (i % 32))) % 8589934592

private def candidate (n : ℕ) : ℕ :=
  let q := n / 1901
  let s := seedAt (n % 1901)
  factorAt (indexAt ((q % 6073 + (q / 6073 % 6072 + 1) * s) % 6073))

def isComposite (n : ℕ) : Bool :=
  W20CompositeOracle.trialComposite n || W20CompositeOracle.properFactor n (candidate n)

theorem isComposite_sound {n : ℕ} (h : isComposite n = true) : ¬ n.Prime := by
  have hh : W20CompositeOracle.trialComposite n = true ∨
      W20CompositeOracle.properFactor n (candidate n) = true := by
    simpa only [isComposite, Bool.or_eq_true] using h
  exact hh.elim W20CompositeOracle.trialComposite_sound W20CompositeOracle.properFactor_sound

end W20FactorDispatch

#print axioms W20FactorDispatch.isComposite_sound

namespace FleetCertificate.Dispatch104

open W20FactorDispatch

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem small_pure : smallPureCheck W20FactorDispatch.isComposite = true := by
  decide +kernel
#print axioms small_pure

private def sSubtree104 : State := ⟨[262111, 144061, 24571, 7927, 761, 3], 77, 262112⟩
private def pSubtree104 : List ℕ := [9,10,3,2,3,0,0,7,3,0,0,0,5,3,2,0,0,0,0,0,6,0,0,0,0,0,0,3,0,0,0,5,0,0,0,9,9,5,0,3,0,0,0,0,0,5,0,7,6,8,0,4,0,0,0,0,0,6,0,0,0,3,0,0,0,0,3,0,0,6,7,0,4,0,0,0,0,5,0,0,0,0,0,0,5,6,0,0,0,0,0,0,0,0,0,0,2,0,5,2,0,0,0,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem direct_plan_104 :
    checkPlan (leafOKLinearDirect isComposite) (leafOKLinearDirect isComposite)
      (children isComposite) pSubtree104 [sSubtree104] = true := by
  decide +kernel
#print axioms direct_plan_104

end FleetCertificate.Dispatch104
