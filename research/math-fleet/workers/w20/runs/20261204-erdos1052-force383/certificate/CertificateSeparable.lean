import Mathlib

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
