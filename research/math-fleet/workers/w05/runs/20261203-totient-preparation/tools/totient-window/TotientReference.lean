import Mathlib.Data.Nat.Totient

-- Kernel-computed reference values for the generic sieve's small-input test.
example : (List.range 33).map Nat.totient =
    [0, 1, 1, 2, 2, 4, 2, 6, 4, 6, 4, 10, 4, 12, 6, 8, 8,
     16, 6, 18, 8, 12, 10, 22, 8, 20, 12, 18, 12, 28, 8, 30, 16] := by
  decide
