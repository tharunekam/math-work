import ResidualFiveRange5911

/-! Six-factor ranges for the stripped Euler balance. -/

namespace ResidualEffectiveBound

def sixSlice4d7f (N k₀ a : Nat) : List (Nat × List Nat) :=
  if k₀ ≤ a+1 then
    (successorSearch5911 fiveOddCandidate5911 1 6 (2^a+1) (2^(a+1-k₀)*N) 3).map
      (fun ps => (a,ps))
  else []

def sixRange4d7f (N k₀ : Nat) : List (Nat × List Nat) :=
  (List.range (residualMaxExponent 6 N + 1)).flatMap (sixSlice4d7f N k₀)

end ResidualEffectiveBound
