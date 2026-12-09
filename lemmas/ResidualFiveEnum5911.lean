import ResidualFiveFast5911

/-! An exact terminal test and a necessary successor-divisibility test for residual Euler balances. -/

namespace ResidualEffectiveBound

/-- The sorted least-factor interval, filtered by admissibility and divisibility of the
current integer coefficient by the successor of the candidate. -/
def successorHeads5911 (accept : Nat → Bool) (slots C B lower : Nat) : List Nat :=
  let gap := B - C
  let lo := max lower ((C + gap - 1) / gap)
  let hi := slots * B / gap - 1
  (List.range' lo (hi+1-lo)).filter fun p => accept p && B % (p+1) == 0

/-- Search sorted residual lists with constant left coefficient and an integral right
coefficient. For zero or one remaining slot use the direct terminal test. -/
def successorSearch5911 (accept : Nat → Bool) (spacing : Nat) :
    Nat → Nat → Nat → Nat → List (List Nat)
  | 0, C, B, lower => fastFactorSearch accept spacing 0 C B lower
  | 1, C, B, lower => fastFactorSearch accept spacing 1 C B lower
  | k+2, C, B, lower =>
    if C < B then (successorHeads5911 accept (k+2) C B lower).flatMap fun p =>
      (successorSearch5911 accept spacing (k+1) C (B / (p+1) * p) (p+spacing)).map (p :: ·)
    else if C = B then [[]] else []

end ResidualEffectiveBound
