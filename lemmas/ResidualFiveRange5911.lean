import ResidualFiveEnum5911
import ResidualDyadicSearch6070

/-! Exponent slices for stripped Euler balances with five odd prime factors. -/

namespace ResidualEffectiveBound

/-- The necessary divisibility tests used in the four-factor search by session 6070. -/
def fiveOddCandidate5911 (p : Nat) : Bool :=
  p % 2 == 1 && (p == 3 || p % 3 != 0) && (p == 5 || p % 5 != 0)

/-- Retain both the exponent and the list of Euler factors. -/
def fiveSlice5911 (N k₀ a : Nat) : List (Nat × List Nat) :=
  if k₀ ≤ a+1 then
    (successorSearch5911 fiveOddCandidate5911 1 5 (2^a+1) (2^(a+1-k₀)*N) 3).map
      (fun ps => (a,ps))
  else []

def fiveRange5911 (N k₀ : Nat) : List (Nat × List Nat) :=
  (List.range (residualMaxExponent 5 N + 1)).flatMap (fiveSlice5911 N k₀)

end ResidualEffectiveBound
