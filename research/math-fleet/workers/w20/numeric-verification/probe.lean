import Mathlib

/- Numeric6: two independent ordinary kernel computations over exact recorded
preorder instructions. First the representative 104-node no281 subtree, then
the full 6889-node no281 root. This does not assert the target theorem. -/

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

namespace FleetCertificate.Numeric6

open W20CompositeOracle

private def sSubtree104 : State := ⟨[262111, 144061, 24571, 7927, 761, 3], 77, 262112⟩
private def pSubtree104 : List ℕ := [9,10,3,2,3,0,0,7,3,0,0,0,5,3,2,0,0,0,0,0,6,0,0,0,0,0,0,3,0,0,0,5,0,0,0,9,9,5,0,3,0,0,0,0,0,5,0,7,6,8,0,4,0,0,0,0,0,6,0,0,0,3,0,0,0,0,3,0,0,6,7,0,4,0,0,0,0,5,0,0,0,0,0,0,5,6,0,0,0,0,0,0,0,0,0,0,2,0,5,2,0,0,0,0]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem direct_plan_104 :
    checkPlan (leafOKLinearDirect isComposite) (leafOKLinearDirect isComposite)
      (children isComposite) pSubtree104 [sSubtree104] = true := by
  decide +kernel
#print axioms direct_plan_104

private def sRoot6889 : State := no383Initial
private def pRoot6889c0 : List ℕ := [16,12,7,0,6,0,0,0,0,8,0,0,10,0,0,7,0,0,0,5,0,0,0,0,0,0,9,0,0,7,0,0,0,5,0,5,0,0,0,4,0,0,0,0,0,6,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,11,9,0,0,8,5,0,0,3,0,5,0,4,5,0,0,4,0,0,0,0,6,4,0,3,0,5,5,0,9,8,4,0,5,0,0,0,4,0,6,0,3,2,0,4,0,0,4,5,0,0,0,3,0,0,7,0,6,3,3,0,4,0,0,0]
private def pRoot6889c1 : List ℕ := [3,0,0,0,10,3,0,0,3,0,5,2,2,2,3,0,0,0,8,5,0,4,4,0,0,0,0,9,7,4,0,0,0,0,0,4,0,0,0,0,0,0,0,7,4,0,0,3,3,0,4,3,0,0,2,4,0,0,5,3,0,0,3,2,3,0,5,0,7,6,4,0,0,0,4,0,2,0,0,0,0,5,0,5,3,0,0,3,0,0,0,0,0,8,0,0,0,0,7,0,0,0,0,0,0,0,0,8,8,0,0,0,0,7,0,4,4,0,0,0,0,0,7,4,0,0,6,0]
private def pRoot6889c2 : List ℕ := [3,0,0,0,2,0,0,6,0,3,0,0,0,0,0,0,0,8,7,4,0,0,4,0,0,4,0,0,0,6,0,5,2,0,0,0,0,0,0,0,0,6,0,3,3,0,0,0,0,0,0,4,0,6,6,0,0,5,4,0,0,0,4,0,0,4,0,0,0,0,0,0,0,4,6,0,0,0,9,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,5,0,0,3,0,0,0,9,6,4,0,0,0,0,5,0,0,0,3,0,4,0,0,0,0,6,9,9,0,0,0,0]
private def pRoot6889c3 : List ℕ := [0,8,0,0,0,0,0,0,0,0,6,5,0,0,7,6,4,0,4,3,0,0,0,3,2,3,0,0,0,0,0,0,4,4,0,0,3,5,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,5,0,0,0,9,0,8,0,0,0,0,7,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,6,0,6,5,0,5,6,0,0,6,6,0,0,0,6,0,0,0,0,0,0,6,7,0,5,0,0,0,4,0,0,0,5,3,0,5,0,7,0,0,0]
private def pRoot6889c4 : List ℕ := [0,7,0,0,0,4,0,0,0,7,0,0,0,0,0,4,4,4,3,0,0,0,0,0,0,0,0,0,0,0,3,0,0,4,0,4,3,4,0,4,0,0,0,0,0,0,0,5,0,0,0,3,0,7,0,7,0,0,0,0,0,6,0,0,0,0,0,0,0,6,8,0,0,0,0,0,0,0,0,0,0,0,5,0,4,0,0,0,8,3,4,0,0,0,0,5,0,0,0,0,0,0,13,8,0,7,0,0,7,0,0,0,5,0,0,0,0,0,0,9,0,0,8,0,6,0,4,6]
private def pRoot6889c5 : List ℕ := [0,0,7,0,0,5,4,0,3,0,0,3,0,0,4,0,0,0,0,4,0,0,3,0,0,0,6,0,0,4,4,4,4,0,0,0,0,0,5,4,5,0,4,0,0,0,0,0,4,4,0,0,0,5,0,0,4,4,0,0,0,6,0,0,0,5,0,0,3,0,0,0,0,0,0,7,0,0,0,0,0,0,9,10,0,5,5,0,0,0,0,4,5,7,0,0,0,0,0,0,0,0,3,0,8,7,0,0,0,0,5,0,0,0,8,8,0,0,0,5,0,0,0,0,7,0,0,0]
private def pRoot6889c6 : List ℕ := [6,0,0,0,0,0,0,8,10,0,5,0,5,0,0,0,0,6,6,0,0,0,0,0,0,0,0,9,9,0,0,0,0,8,0,0,0,0,0,0,0,0,0,5,3,0,0,2,0,11,12,9,0,5,0,5,5,0,0,0,0,0,0,0,6,0,6,0,0,0,0,0,0,7,5,5,0,4,0,0,0,0,0,0,7,0,0,7,0,0,4,0,0,0,0,0,0,4,0,0,0,3,0,0,0,5,6,5,0,4,0,3,4,0,0,0,5,4,0,0,0,0,0,0,0,0,0,0]
private def pRoot6889c7 : List ℕ := [10,10,5,0,4,0,3,0,0,4,0,0,0,7,6,5,5,0,4,0,0,3,0,4,0,3,0,0,0,4,0,0,0,3,0,10,0,3,7,0,0,5,0,0,0,0,6,3,0,0,5,4,3,0,0,0,5,3,3,0,3,0,0,4,4,3,0,0,0,0,0,6,0,0,4,0,0,0,0,5,0,6,0,0,7,0,6,0,0,4,0,0,4,0,3,3,0,0,0,6,0,0,0,0,0,3,0,0,0,3,0,0,0,7,5,5,0,0,0,0,0,0,0,5,0,0,0,0]
private def pRoot6889c8 : List ℕ := [0,0,3,0,0,0,5,0,0,0,0,9,9,0,4,0,3,0,4,0,0,0,7,0,4,0,0,3,2,9,0,0,3,3,0,0,0,9,0,0,0,0,0,3,0,0,0,4,0,0,4,0,0,5,0,4,0,0,0,3,0,3,0,0,4,5,4,4,0,3,0,0,3,0,0,2,0,0,0,6,6,0,4,4,0,0,0,4,0,3,0,0,0,0,0,5,0,0,0,8,5,5,5,5,2,0,0,0,0,3,0,0,2,0,6,0,7,7,4,0,0,0,0,4,0,3,0,6]
private def pRoot6889c9 : List ℕ := [7,0,0,0,0,6,4,0,0,0,0,0,0,5,0,0,0,7,0,0,0,0,7,0,0,4,0,3,0,4,0,4,0,0,4,0,3,0,3,0,0,3,0,5,4,0,0,0,4,0,0,0,0,0,0,4,0,0,3,0,0,0,0,0,8,7,0,0,0,0,0,0,0,0,0,7,7,0,0,0,5,0,0,0,0,0,0,0,0,0,0,11,8,0,0,0,5,0,5,0,0,0,0,7,0,0,7,0,0,5,0,0,0,0,0,4,0,0,0,3,0,0,5,5,0,4,4,2]
private def pRoot6889c10 : List ℕ := [0,0,0,0,0,0,0,9,10,3,2,3,0,0,7,3,0,0,0,5,3,2,0,0,0,0,0,6,0,0,0,0,0,0,3,0,0,0,5,0,0,0,9,9,5,0,3,0,0,0,0,0,5,0,7,6,8,0,4,0,0,0,0,0,6,0,0,0,3,0,0,0,0,3,0,0,6,7,0,4,0,0,0,0,5,0,0,0,0,0,0,5,6,0,0,0,0,0,0,0,0,0,0,2,0,5,2,0,0,0,0,0,5,5,4,3,2,0,0,3,2,0,0,0,0,0,5,0]
private def pRoot6889c11 : List ℕ := [5,6,0,0,0,6,0,0,0,0,0,0,0,11,8,6,0,0,4,2,0,0,4,0,0,5,5,0,4,3,2,2,4,0,0,3,0,0,3,0,5,6,0,4,0,0,4,3,0,0,0,4,3,0,0,0,2,9,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,6,6,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,6,6,0,0,0,0,0,0,0,0,0,6,0,0,4,0,0,0,7,0,6,0,0,5,0]
private def pRoot6889c12 : List ℕ := [0,4,0,0,0,5,0,5,0,5,6,0,7,6,0,5,5,0,0,4,0,0,0,5,5,5,5,4,0,3,0,5,0,4,4,2,0,0,3,0,0,0,0,3,0,0,0,0,0,5,3,0,5,4,0,3,3,0,3,0,3,0,0,0,7,4,0,4,0,0,0,4,0,3,4,0,0,0,3,3,0,0,5,0,5,0,0,4,4,0,3,3,2,0,0,0,0,0,5,0,5,4,5,5,0,4,4,0,0,0,0,0,0,0,0,4,4,3,0,0,0,4,4,4,3,0,0,0]
private def pRoot6889c13 : List ℕ := [0,3,5,0,0,5,0,0,0,3,0,0,0,0,6,0,0,0,0,5,0,0,0,9,0,9,5,6,6,0,5,0,4,0,3,0,0,0,0,0,0,0,0,0,6,6,6,6,0,5,0,5,0,5,5,4,0,4,0,4,0,0,0,0,0,0,0,4,0,0,6,0,9,7,6,5,0,4,0,3,0,0,5,6,0,5,0,0,9,0,0,5,0,5,0,0,4,4,0,0,0,0,6,0,0,0,0,0,0,9,5,0,0,0,0,4,5,0,0,4,0,0,0,7,5,3,0,0]
private def pRoot6889c14 : List ℕ := [3,0,0,0,0,6,6,3,0,2,3,0,0,3,0,0,3,0,0,0,6,5,3,0,0,3,0,0,0,0,0,4,4,0,0,0,0,3,0,0,0,4,5,0,0,7,0,0,4,0,3,0,4,0,0,5,3,2,0,4,3,2,2,0,0,7,5,5,0,0,0,5,7,6,0,0,0,0,0,0,0,4,3,0,0,0,3,0,0,5,0,0,4,0,0,5,4,5,0,0,0,0,0,0,0,0,0,0,6,0,5,0,0,5,5,4,0,3,0,0,0,0,0,0,0,0,0,7]
private def pRoot6889c15 : List ℕ := [5,0,4,4,4,0,3,0,0,0,0,5,4,3,0,4,0,3,0,3,0,3,3,0,0,6,5,5,0,0,0,0,4,0,0,0,4,4,0,4,0,3,0,0,0,0,0,7,7,7,4,0,0,7,6,0,8,0,0,0,0,0,0,0,0,5,0,5,0,0,0,0,0,0,6,0,7,4,0,4,0,0,0,0,0,5,4,0,0,0,0,7,4,0,0,0,0,6,5,0,4,0,0,4,0,5,0,0,0,0,0,5,0,0,4,0,0,0,0,0,0,5,5,0,7,0,0,0]
private def pRoot6889c16 : List ℕ := [0,0,0,4,0,4,0,0,0,0,6,0,0,0,0,0,0,0,5,0,0,4,0,0,0,7,6,0,6,5,0,0,5,4,0,3,2,0,0,0,6,0,4,0,0,0,6,0,0,0,5,3,3,0,0,0,0,0,4,3,0,0,0,4,4,0,0,0,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,8,11,10,0,0,10,8,0,0,0,0,0,0,0,0,0,9,9,5,0,0,0,0,0,0,0,5,0,0,0,0,0,5,5,0,0,0,0,4,0,0,0,0,0,7]
private def pRoot6889c17 : List ℕ := [10,5,4,0,0,0,0,5,5,4,3,0,0,0,0,0,0,0,0,0,3,0,7,5,5,4,3,0,0,0,0,0,0,4,3,0,0,0,3,4,0,0,0,0,0,0,0,0,0,3,5,0,0,5,0,0,0,0,0,0,7,6,0,0,0,0,0,0,0,5,6,0,0,0,0,0,0,0,0,0,8,0,0,0,0,7,0,0,0,0,0,0,6,5,3,0,0,3,3,0,0,4,0,3,4,0,2,0,0,0,12,6,0,0,7,5,0,5,4,0,0,3,0,0,0,8,0,8]
private def pRoot6889c18 : List ℕ := [0,0,5,0,0,0,0,0,0,0,0,0,0,0,8,0,6,0,0,0,0,0,8,0,0,5,2,3,0,3,0,0,0,6,5,0,0,0,0,0,0,3,0,0,3,0,4,0,0,6,0,0,0,0,0,8,8,4,3,0,0,7,5,0,0,0,0,3,0,6,0,6,2,0,0,5,3,0,4,0,0,4,0,0,3,0,3,0,0,0,3,0,4,4,0,0,0,0,3,4,0,0,2,4,0,0,4,0,0,0,4,4,4,0,0,0,0,0,7,8,4,0,3,0,0,3,2,0]
private def pRoot6889c19 : List ℕ := [5,0,0,0,0,0,2,0,5,6,0,0,6,4,0,0,5,0,0,0,0,2,0,0,0,0,4,5,0,0,4,0,3,0,0,8,3,0,0,2,0,7,0,0,0,6,3,0,3,0,2,0,0,0,6,0,0,0,0,0,7,0,4,0,5,5,0,0,4,0,5,4,5,0,4,0,0,0,0,0,0,0,0,4,0,0,0,7,7,7,0,0,0,0,0,0,0,0,0,0,0,0,8,9,4,0,3,2,4,0,3,0,0,0,0,6,0,3,0,0,0,0,0,3,0,0,0,0]
private def pRoot6889c20 : List ℕ := [0,0,0,0,0,7,7,11,12,7,0,0,0,0,0,0,5,0,4,0,0,0,0,6,6,0,0,0,0,0,0,0,6,6,6,0,0,6,0,5,6,0,4,0,0,0,0,4,0,0,0,0,4,5,0,4,3,0,5,5,0,0,0,4,0,0,0,0,0,5,0,5,5,0,0,0,0,0,0,0,0,4,0,0,5,0,5,6,0,4,0,0,0,0,3,0,0,0,0,0,0,9,6,0,0,0,4,0,0,0,5,0,3,0,4,4,0,0,0,0,6,8,4,0,3,0,0,0]
private def pRoot6889c21 : List ℕ := [0,5,0,0,0,0,0,0,7,7,5,0,0,4,0,0,0,2,5,3,0,5,0,4,0,3,0,0,0,0,0,0,0,0,0,6,9,0,0,0,0,0,5,0,0,0,0,0,0,0,0,4,0,4,5,0,0,4,0,0,0,0,0,0,12,6,6,0,0,0,5,0,5,4,0,0,5,7,0,0,0,5,2,0,0,4,2,0,0,0,0,3,4,0,0,0,3,4,0,3,6,0,0,0,6,0,0,0,5,0,0,5,0,0,0,2,8,0,5,0,5,0,0,0,0,0,6,5]
private def pRoot6889c22 : List ℕ := [5,4,0,0,0,0,0,0,7,0,5,0,0,0,0,0,0,4,0,0,0,0,0,0,5,5,0,5,5,3,0,4,0,4,0,3,0,0,0,0,0,0,0,0,9,9,3,2,4,4,0,4,0,4,0,0,0,0,7,4,0,0,0,5,0,5,0,0,3,0,0,0,5,0,0,0,0,5,0,0,0,0,0,3,3,0,0,5,0,0,0,0,8,6,0,3,0,5,0,0,4,0,5,5,0,0,0,0,0,0,0,3,4,0,4,0,3,0,0,5,3,0,0,4,0,0,0,0]
private def pRoot6889c23 : List ℕ := [5,5,5,5,0,4,0,3,0,0,0,0,0,3,0,0,0,0,0,0,4,0,0,8,0,0,0,0,6,0,0,0,0,0,0,0,6,0,0,4,0,0,0,0,7,0,0,7,9,0,0,0,0,0,0,0,0,0,7,7,3,0,3,0,0,3,0,0,0,3,3,0,0,3,3,3,0,0,0,0,6,0,5,0,4,4,3,0,0,0,0,0,0,5,0,4,0,0,6,0,0,7,0,5,4,0,3,0,0,0,0,6,8,0,0,0,0,6,5,0,0,0,0,0,0,0,0,0]
private def pRoot6889c24 : List ℕ := [5,0,0,0,0,0,0,0,0,5,5,5,4,0,7,7,0,5,0,0,4,4,0,0,0,0,0,6,6,5,0,4,0,0,0,6,7,6,0,0,5,0,0,0,0,0,0,0,6,0,0,0,3,0,0,5,5,0,4,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,5,0,0,0,5,0,5,4,0,0,0,0,5,5,0,0,5,0,6,0,0,6,0,0,5,0,0,4,3,0,0,4,0,0,0,0,0,0,0,0,0,0,0,10,0,0,9,0,0,7,7,0,0,0]
private def pRoot6889c25 : List ℕ := [0,5,0,0,0,5,6,0,0,0,6,0,6,0,0,5,0,0,6,0,0,3,4,0,0,0,0,0,0,0,0,6,7,0,0,6,0,0,0,0,0,7,0,0,8,0,7,0,0,0,0,0,5,0,0,5,4,0,0,0,0,0,6,0,7,6,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,6,9,8,0,5,6,0,6,0,0,0,0,0,0,0,0,7,6,0,7,0,0,7,8,0,0,6,4,0,0,0,0,0,7,3,0,0,4,0,0,0,0,0,0,0]
private def pRoot6889c26 : List ℕ := [6,0,4,0,0,0,0,7,0,4,0,0,0,6,0,4,0,3,0,0,4,0,0,0,0,0,0,0,6,0,0,6,7,0,0,6,4,4,6,0,0,0,0,0,0,0,0,0,0,0,0,6,0,4,0,0,0,0,0,0,4,3,3,0,0,0,0,0,0,6,0,6,6,4,0,4,0,0,0,0,5,0,5,0,0,0,8,0,0,4,3,0,0,0,0,8,6,5,4,0,0,0,3,0,0,0,0,5,0,0,0,0,0,5,4,2,0,3,0,0,0,0,0,5,3,4,0,0]
private def pRoot6889c27 : List ℕ := [0,0,0,5,7,0,0,8,0,5,0,4,4,4,0,0,0,0,0,6,0,2,0,4,0,4,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,5,6,4,0,0,0,0,0,0,4,4,0,5,0,3,0,0,0,8,6,0,5,0,0,0,6,0,6,5,0,0,5,4,0,0,0,0,5,0,0,0,6,0,3,3,0,0,5,5,0,0,4,0,0,0,0,0,4,0,4,0,2,0,0,4,0,0,0,4,0,5,0,0,0,0,0,0,6,0,0,6,0,5,0,0,4,4]
private def pRoot6889c28 : List ℕ := [2,0,0,0,0,0,0,0,5,0,6,0,0,0,5,0,6,6,0,0,0,5,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,5,0,0,0,0,0,0,7,0,0,0,5,0,4,0,0,0,0,0,0,0,7,0,6,0,5,6,0,5,0,0,4,0,0,0,6,0,0,5,0,6,5,5,0,0,0,0,0,0,0,5,5,0,0,0,0,0,5,5,0,0,0,0,0,0,5,0,7,5,0,0,4,3,0,3,4,0,3,0,0,6,4,5,5,5,4,0,0]
private def pRoot6889c29 : List ℕ := [0,0,0,0,0,3,0,4,0,0,0,4,4,4,4,0,0,3,0,2,0,0,0,0,3,0,0,0,4,4,5,0,5,0,0,4,0,0,0,0,0,0,5,0,0,5,5,5,0,4,0,4,0,0,0,0,0,0,0,0,6,0,0,4,0,0,0,4,0,0,0,4,0,0,7,0,6,0,0,0,0,0,5,0,0,0,0,0,5,0,0,0,0,0,8,10,0,10,0,5,0,0,0,4,5,0,0,0,0,7,6,0,0,0,0,6,8,0,0,0,0,0,0,0,0,0,6,6]
private def pRoot6889c30 : List ℕ := [0,0,0,0,7,7,0,6,0,4,0,0,0,0,0,0,6,0,6,0,7,0,0,0,4,0,0,0,0,0,4,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,5,0,0,0,0,6,0,4,0,0,0,0,0,8,0,0,8,0,0,0,0,0,0,0,0,0,10,0,0,8,0,7,0,5,0,4,7,0,6,7,0,7,6,0,0,0,0,0,6,6,0,6,5,0,0,6,0,0,0,0,0,4,0,5,0,0,4,0,0,0,0,0,0,0,6,5,7,0,0,6,0,4]
private def pRoot6889c31 : List ℕ := [4,0,0,0,4,0,0,3,0,0,0,0,6,0,0,0,0,0,5,4,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6,5,0,0,5,0,0,0,4,0,0,4,0,0,0,4,0,0,0,0,0,6,0,0,5,0,0,4,4,6,0,0,5,0,2,4,4,0,0,0,6,5,0,0,0,0,0,0,0,0,0,0,7,0,0,0,0,6,0,0,4,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,6,0,0,0,0,0,0,0,4,0]
private def pRoot6889c32 : List ℕ := [0,7,7,0,7,5,0,0,0,0,0,5,5,0,0,0,4,0,0,0,0,8,0,0,0,0,0,0,0,0,3,0,0,7,0,0,4,6,6,0,4,6,0,6,0,6,0,0,0,0,0,6,4,0,0,0,0,5,0,0,0,0,4,0,5,0,0,0,4,0,0,4,3,0,3,4,0,3,0,0,0,5,0,4,0,3,3,0,0,0,4,0,0,6,0,4,0,3,6,0,0,0,4,0,4,0,0,0,0,4,0,0,0,12,14,0,10,7,0,0,0,4,0,4,0,4,0,0]
private def pRoot6889c33 : List ℕ := [4,0,3,0,6,7,0,6,0,0,0,0,0,7,6,0,0,0,0,8,10,0,6,4,0,0,0,5,5,0,0,0,0,0,0,5,0,4,0,0,0,6,5,4,0,0,4,0,0,0,3,2,2,2,5,5,0,0,0,2,2,0,5,0,0,0,6,4,4,0,3,0,0,0,3,0,3,2,0,0,8,0,6,0,0,0,5,0,0,0,5,0,0,0,0,0,5,0,0,0,7,0,4,0,0,3,0,7,0,5,3,0,4,5,3,0,4,5,0,0,0,3,0,0,0,5,0,0]
private def pRoot6889c34 : List ℕ := [0,3,2,3,0,4,2,3,4,3,3,0,0,0,0,0,0,0,6,7,7,0,0,0,0,0,0,5,5,0,0,0,0,0,0,0,0,0,0,0,5,0,5,0,0,0,5,0,0,0,0,0,5,5,0,0,0,5,4,0,3,0,0,4,5,0,0,0,0,4,0,0,0,8,10,0,0,0,10,9,0,0,0,5,0,0,0,0,0,5,0,0,0,6,6,0,0,0,6,0,0,7,6,0,0,0,5,4,5,0,0,0,0,3,4,0,0,0,0,0,0,5,0,0,0,0,0,0]
private def pRoot6889c35 : List ℕ := [0,0,0,0,0,0,0,0,0,14,15,10,5,0,0,4,0,0,0,0,4,0,0,5,0,0,4,0,0,0,4,0,0,0,0,5,6,8,0,0,8,3,4,0,3,0,0,5,5,0,0,0,0,0,0,4,0,3,0,6,5,0,0,0,0,0,5,0,0,3,2,7,0,0,0,6,0,0,0,0,0,6,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,10,10,6,3,3,0,0,4,0,5,0,0,4,0,4,0,0,3,0,7,5,6,0,0,0,0,0,0,4,0]
private def pRoot6889c36 : List ℕ := [0,0,4,6,0,0,0,0,0,0,5,0,0,0,6,0,7,0,6,4,0,4,3,0,0,3,4,3,0,3,3,0,0,3,2,0,0,0,0,0,3,0,0,7,0,0,7,3,0,0,6,3,0,0,0,7,5,0,0,0,0,0,0,0,0,5,5,0,0,0,0,0,6,0,0,0,0,6,0,0,0,6,3,3,0,0,6,4,4,4,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,5,6,0,0,5,4,0,2,0,0,0,3,0,0,0,4,0,0,0,4,6]
private def pRoot6889c37 : List ℕ := [0,7,0,0,7,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,0,6,6,0,7,4,0,3,0,0,5,4,0,3,0,5,0,0,6,6,2,0,0,0,0,3,0,0,0,0,4,0,0,0,4,0,0,3,0,6,0,0,6,0,0,0,0,0,0,0,0,4,5,0,0,4,0,0,0,0,0,0,0,8,7,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0,4,5,0,0,0,5,5,0,0,6,5,4,0,0,0,0,0,0,0,0,0,0,0,0,4,0,0,0]
private def pRoot6889c38 : List ℕ := [0,0,6,0,0,7,6,0,0,0,0,5,4,0,4,5,0,0,4,4,0,4,0,0,0,0,0,0,0,0,0,0,0,7,8,0,0,7,0,0,0,0,0,7,7,0,6,0,6,6,5,4,0,0,0,5,6,0,4,0,0,0,6,0,5,4,0,0,0,0,0,0,0,0,0,0,4,3,0,0,0,0,5,4,3,0,4,0,0,0,0,0,0,5,6,0,0,0,0,0,5,6,0,5,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,8,6,0,5,0,4,0,2]
private def pRoot6889c39 : List ℕ := [0,5,0,5,4,0,3,0,3,0,3,0,3,0,3,0,4,3,0,0,0,6,6,0,0,5,0,0,0,5,0,2,0,0,2,5,0,0,5,0,0,0,0,4,0,0,8,7,0,0,0,0,0,0,0,11,11,7,0,0,0,0,0,0,4,0,5,8,7,0,0,6,4,5,0,0,0,0,0,4,4,5,0,0,4,0,0,0,0,0,6,5,0,4,4,0,0,0,0,0,0,0,0,6,0,0,5,0,0,0,0,0,4,2,2,5,0,0,4,0,0,0,0,0,0,7,7,0]
private def pRoot6889c40 : List ℕ := [0,0,5,0,0,0,0,0,0,3,0,6,7,4,0,0,0,5,0,0,3,0,0,6,5,4,0,0,0,0,0,0,0,0,0,0,4,0,0,0,3,0,10,9,5,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,5,6,0,0,4,0,3,0,5,0,2,7,0,4,0,0,0,0,0,0,0,0,0,0,4,6,0,0,0,5,0,0,0,0,0,0,0,0,6,0,0,0,5,5,0,0,0,0,0,0,0,7,0,0,0,0,0,0,0,0,0,0,0,9,0,0,0,0]
private def pRoot6889c41 : List ℕ := [6,0,0,0,0,0,0,0,0,6,0,0,7,6,0,0,0,4,0,0,5,5,0,4,0,4,5,4,4,0,6,0,0,0,5,0,0,0,0,0,0,0,3,0,0,3,4,0,3,0,0,0,4,0,0,0,7,0,6,0,6,0,0,5,8,6,6,0,6,4,0,6,0,5,0,0,0,0,0,0,6,6,0,6,0,5,0,4,0,0,0,4,0,0,0,5,2,0,4,0,0,0,0,3,0,4,0,5,0,4,0,0,0,3,0,0,4,0,0,0,5,5,0,6,0,5,0,4]
private def pRoot6889c42 : List ℕ := [0,0,0,4,0,0,0,0,0,3,0,0,0,5,4,4,5,0,0,5,0,4,0,0,0,0,0,4,0,0,0,5,5,0,0,0,5,4,0,3,5,0,0,5,0,0,4,2,0,0,3,0,0,4,0,0,0,0,6,4,0,3,0,0,4,4,5,0,0,4,0,0,3,0,0,0,5,6,0,6,7,6,6,6,0,0,0,0,0,0,0,0,0,0,0,7,6,5,0,0,0,0,6,0,0,0,0,0,0,0,0,4,0,0,0,6,8,0,0,0,4,5,0,0,0,0,0,6]
private def pRoot6889c43 : List ℕ := [0,0,0,0,5,7,0,0,0,0,6,0,0,0,0,0,0,4,0,0,0,0,0,6,0,0,5,0,0,4,4,4,6,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,5,0,0,5,7,0,8,8,0,7,8,0,7,0,7,0,7,7,0,0,6,0,6,5,4,0,0,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,8,0,6,0,6,0,0,0,0,0,0,0,3,3,0,0,7,0,6,7,0,6,6,0,5,0,4,4,0,0]
private def pRoot6889c44 : List ℕ := [0,3,0,0,0,4,2,4,0,4,0,0,0,0,3,0,0,0,0,0,4,0,0,6,6,5,4,5,0,0,6,0,0,0,0,0,0,0,6,6,0,0,6,0,0,0,6,4,0,4,0,0,3,0,0,0,0,3,0,0,0,0,0,0,4,0,0,0,0,0,0,0,5,0,5,0,5,0,0,0,0,0,5,7,0,0,0,0,0,0,0,3,3,0,0,0,0,5,6,6,0,0,0,7,0,0,0,0,0,0,0,0,0,6,8,0,0,8,7,5,0,5,0,0,0,0,0,0]
private def pRoot6889c45 : List ℕ := [6,0,4,5,5,4,0,3,0,0,0,0,0,0,0,0,0,0,4,0,3,6,0,0,0,6,4,4,0,0,0,4,3,0,0,0,0,5,3,3,0,3,2,0,0,5,4,0,3,0,0,0,0,0,6,0,0,4,3,3,0,0,4,3,2,0,0,0,0,0,6,7,0,7,0,8,0,0,7,7,5,5,4,4,0,0,0,0,0,0,0,0,6,3,0,4,3,0,0,0,0,0,0,0,0,5,4,3,0,0,0,0,0,0,0,5,3,0,0,3,0,0,6,0,0,7,6,0]
private def pRoot6889c46 : List ℕ := [5,4,3,3,0,0,0,0,0,0,0,0,5,4,0,0,0,0,0,0,0,6,0,0,6,0,0,5,0,0,0,4,3,0,0,0,0,0,0,5,0,0,5,0,0,0,0,0,7,0,0,5,0,0,4,0,0,0,6,5,4,0,0,0,0,0,5,5,0,6,6,4,0,0,3,0,0,0,0,0,4,0,3,3,0,4,0,0,0,4,0,5,4,4,4,0,0,0,0,0,3,0,0,5,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,4,8,8,5,0,5,0,5,0]
private def pRoot6889c47 : List ℕ := [0,0,0,3,0,6,7,0,8,7,0,8,0,0,6,6,0,0,0,0,0,0,0,0,6,5,0,0,0,0,6,5,4,0,0,3,0,0,0,4,4,3,0,0,0,0,0,0,0,0,0,0,8,8,6,3,0,5,0,0,0,3,4,0,0,0,5,4,3,0,0,3,2,0,3,2,4,3,3,0,0,3,0,0,0,7,4,4,2,0,0,6,3,0,4,5,0,0,0,0,2,0,3,0,4,2,2,0,0,5,4,0,0,0,0,0,5,0,0,0,0,0,0,0,7,6,0,7]
private def pRoot6889c48 : List ℕ := [5,0,0,0,0,0,5,5,0,4,0,0,0,0,0,0,0,0,0,8,7,6,4,0,0,6,0,0,0,5,0,0,0,3,5,0,0,0,0,5,4,3,0,0,3,2,0,4,3,3,0,0,3,0,0,0,0,7,5,0,5,4,3,0,0,2,0,0,0,4,0,0,5,2,2,3,5,0,0,4,3,0,3,3,0,0,0,0,5,0,0,0,0,5,0,0,0,0,5,0,5,4,0,0,0,5,3,2,0,0,0,4,4,0,4,0,4,0,0,0,6,7,5,0,0,0,5,0]
private def pRoot6889c49 : List ℕ := [5,0,0,0,0,5,6,0,0,0,0,0,0,0,0,0,7,0,0,0,0,6,0,0,0,0,0,6,7,0,0,0,0,7,4,0,5,0,0,0,4,0,2,0,5,5,5,0,4,0,0,0,3,0,0,0,0,0,0,0,6,0,0,0,0,0,0,6,0,5,0,4,0,3,4,0,4,4,0,0,0,3,0,0,0,6,0,5,4,0,0,2,0,4,0,3,0,0,6,4,0,0,6,4,0,0,5,5,0,0,0,3,0,4,0,0,0,4,5,0,5,0,4,0,4,3,4,0]
private def pRoot6889c50 : List ℕ := [0,0,0,0,0,4,4,0,0,4,4,0,4,0,0,0,0,4,0,3,3,0,0,4,0,4,0,0,0,5,0,2,0,10,0,9,6,0,0,0,0,5,0,4,5,0,0,7,0,0,0,8,7,0,0,0,0,0,0,0,0,0,8,7,5,5,0,0,4,0,3,0,0,5,0,0,0,4,3,4,3,0,0,2,5,3,0,0,6,6,0,0,0,0,0,0,0,5,5,0,0,4,0,0,0,0,3,0,0,5,0,4,3,0,0,0,4,4,0,0,0,0,0,0,0,0,7,7]
private def pRoot6889c51 : List ℕ := [0,0,0,0,5,0,0,0,5,6,0,0,6,0,0,0,0,7,0,0,0,0,6,5,0,4,0,0,0,0,0,0,5,0,5,0,0,5,0,0,0,0,0,0,6,7,0,6,5,0,0,4,0,0,6,6,4,5,0,4,0,0,0,0,5,4,5,0,0,0,0,0,3,4,0,0,0,4,0,4,0,0,0,4,0,0,5,0,4,3,2,3,4,0,0,0,0,0,0,0,10,0,0,0,0,4,0,4,0,0,0,6,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def pRoot6889c52 : List ℕ := [5,7,0,0,0,0,5,0,0,0,0,0,0,0,0,0,7,5,0,0,0,4,0,0,5,4,0,0,0,0,0,0,0,0,0,0,0,8,0,0,6,0,5,0,3,3,0,4,3,0,3,6,0,0,0,0,0,0,6,0,0,0,0,0,0,0,7,0,5,4,0,0,0,4,4,0,4,0,4,0,0,0,0,0,5,0,4,0,0,0,5,0,0,0,8,0,5,0,0,4,0,0,0,6,4,5,0,5,0,0,0,6,0,6,0,0,0,0,0,0,3,0,2,4,4,0,0,0]
private def pRoot6889c53 : List ℕ := [3,0,5,4,0,0,5,5,5,0,0,0,0,7,0,7,5,5,0,0,5,0,0,0,0,4,3,0,0,0,5,0,0,0,4,4,0,0,2,3,0,0,6,0,0,5,5,0,0,4,0,0,0,0,0,0,0,5,5,0,0,4,0,0,0,0,0,0,6,0,6,6,0,0,5,0,0,0,0,0,0,0,5,0,4,4,0,0,0,0,0,0,5,0,0,0,0,5,3,0,0,0,0,0,0]
private def pRoot6889 : List ℕ := [pRoot6889c0,pRoot6889c1,pRoot6889c2,pRoot6889c3,pRoot6889c4,pRoot6889c5,pRoot6889c6,pRoot6889c7,pRoot6889c8,pRoot6889c9,pRoot6889c10,pRoot6889c11,pRoot6889c12,pRoot6889c13,pRoot6889c14,pRoot6889c15,pRoot6889c16,pRoot6889c17,pRoot6889c18,pRoot6889c19,pRoot6889c20,pRoot6889c21,pRoot6889c22,pRoot6889c23,pRoot6889c24,pRoot6889c25,pRoot6889c26,pRoot6889c27,pRoot6889c28,pRoot6889c29,pRoot6889c30,pRoot6889c31,pRoot6889c32,pRoot6889c33,pRoot6889c34,pRoot6889c35,pRoot6889c36,pRoot6889c37,pRoot6889c38,pRoot6889c39,pRoot6889c40,pRoot6889c41,pRoot6889c42,pRoot6889c43,pRoot6889c44,pRoot6889c45,pRoot6889c46,pRoot6889c47,pRoot6889c48,pRoot6889c49,pRoot6889c50,pRoot6889c51,pRoot6889c52,pRoot6889c53].flatten

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem direct_plan_no281_6889 :
    checkPlan (leafOKLinearDirect isComposite) (leafOKLinearDirect isComposite)
      (children isComposite) pRoot6889 [sRoot6889] = true := by
  decide +kernel
#print axioms direct_plan_no281_6889

end FleetCertificate.Numeric6
