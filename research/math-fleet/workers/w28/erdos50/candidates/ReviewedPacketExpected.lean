import Mathlib

namespace W28Reviewed

/-- Independent guard for the odd-prime margin and the nine actual proper-divisor claims. -/
def RankTwoArithmeticResult : Prop :=
  (∀ (a b c d : Bool) (q : ℕ),
    let D : ℕ := (if a then 5 else 1) * (if b then 17 else 1) *
      (if c then 257 else 1) * (if d then 65537 else 1)
    let H : ℕ := (if a then 4 else 1) * (if b then 16 else 1) *
      (if c then 256 else 1) * (if d then 65536 else 1)
    let L : ℚ :=
      if q % 3 = 1 then 1/(3*((q:ℚ)-1))
      else (2*(q:ℚ)+1)/(3*((q:ℚ)^2-1))
    q.Prime → q ≠ 2 → q ∣ 3*D+1 →
      (3*(D:ℚ)+1)/(4*(D:ℚ)) + 15808/50135805 ≤ (H:ℚ)/(D:ℚ)*(1-L)) ∧
  (∀ j : ℕ, 5 ≤ j → j ≤ 13 →
    ∃ d : ℕ, 1 < d ∧ d < 2^(2^j)+1 ∧ d ∣ 2^(2^j)+1)

def OrdinaryWitnessesResult : Prop :=
  (4 * Nat.totient 27874645 = 3 * 27874645 + 1) ∧
  (4 * Nat.totient 27874645 = 2^18 * 11 * 29) ∧
  (4 * Nat.totient 2330987557377365 = 3 * 2330987557377365 + 1) ∧
  (4 * Nat.totient 2330987557377365 = 2^36 * 11^2 * 29^2)

/-- Independent guard for the supremum over larger radii and the exact
    avoidance coefficient alpha inverse minus one. -/
def PrefixContractionResult : Prop :=
  (∀ (density : ℝ → ℝ) (radius base forcing factor : ℝ),
    0 < radius → 0 ≤ factor → factor < 1 →
    (∀ t : ℝ, radius ≤ t → density t ≤ base) →
    (∀ h : ℝ, 0 < h → h < radius →
      density h ≤ forcing + factor * sSup
        {v : ℝ | ∃ t : ℝ, 2*h ≤ t ∧ v = density t}) →
    ∀ h : ℝ, 0 < h → density h ≤ max base (forcing/(1-factor))) ∧
  (∀ α leftError windowError : ℝ, (1:ℝ)/2 < α →
    0 ≤ leftError → 0 ≤ windowError →
    (∀ ε : ℝ, 0 < ε → leftError ≤ (1/α-1)*leftError+ε) →
    (∀ ε : ℝ, 0 < ε → windowError ≤ (1/α-1)*leftError+ε) →
    leftError = 0 ∧ windowError = 0)

end W28Reviewed

def W28Expected : Prop :=
  W28Reviewed.RankTwoArithmeticResult ∧ W28Reviewed.OrdinaryWitnessesResult ∧ W28Reviewed.PrefixContractionResult
