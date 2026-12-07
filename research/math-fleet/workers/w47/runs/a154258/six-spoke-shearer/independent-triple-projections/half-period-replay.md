# Replaying the square-shift identity

The commutative-ring argument is in PisanoHalfPeriod.lean. In a stock checkout with the upstream Lean and Mathlib pins active, run `lake env lean PisanoHalfPeriod.lean` from the directory holding that source, or supply the path from the mathlib project root. For a kernel dependency audit import the resulting module and use `#print axioms A154258.PisanoHalfPeriod.natFib_half_period`.

The separate arithmetic replay is `node replay-half-period-rings.js`. It checks every modulus from 2 through 10,000 whose minimal period is odd or twice an odd number. For each of the 1,011 qualifying moduli it checks each base index in a minimal period, both for the smallest admissible odd half-period and for three times that value. The 5,023,814 comparisons reproduce the stated scalar identity. The corresponding Lean result requires its own stock kernel receipt.
