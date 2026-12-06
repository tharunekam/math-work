section
variable (round_step : ∀ (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (o : EdgeOracle),
    validEndpoints o → endpointStep → ∀ limit, n≤limit →
    RoundStep (AtRound tour n w) (program tour) (inputWeight n w) (logicalWeight tour n w) o limit n)
variable (round_final : ∀ (tour : Bool) (n : Nat) (w : Nat → Nat → ℝ) (o : EdgeOracle)
    (limit : Nat), RoundFinish (AtRound tour n w) (program tour) (inputWeight n w) o limit n)
variable (cycle_of_optimal_shift : cycleFromPath → ∀ n : Nat, 3≤n →
    ∀ w : Nat → Nat → ℝ, (∀ a b, w a b = w b a) → ∀ path : List Nat,
    path.Perm (List.range (n-1)) →
    (∀ s, s.Perm (List.range (n-1)) →
      pathCost (shifted w (fun v => -w (n-1) v)) path ≤
      pathCost (shifted w (fun v => -w (n-1) v)) s) →
    admissibleTour n w ((n-1)::path))
include round_step round_final cycle_of_optimal_shift
