# Exact coefficient-polynomial SAT search

This solver expands the nine-factor product as an integer multilinear polynomial in the unknown signs. Equal monomials are combined with BigInt arithmetic. Free signs are shared across every coefficient. A product of signs is represented by XOR gates, then each coefficient's permitted integer interval is encoded by a weighted decision diagram.

The fixed degree-64 stem at target137 has 205 unknown signs, 5,940 nonzero coefficient terms across all degrees, and monomials of order at most two. The largest sum of absolute polynomial coefficients is595. Every model is checked against both the expanded polynomial and an independent nine-factor BigInt convolution.

The expander matched 128 deterministic random assignments over four cases. The SAT model count at the unrestricted normalized horizon6 is634, matching the independent exhaustive search. Frozen117 through131 is SAT with an exactly flat witness. Frozen119 through132 is UNSAT, matching the prior exact affine exhaustion. These remain finite computations, and the original infinite statement remains open.

```sh
node polynomial-sat-run.js 131 117 seed131-signs.json
node polynomial-sat-run.js 132 119 seed131-signs.json
node polynomial-sat-run.js 132 64 seed131-signs.json
```

The weighted decision-diagram module is the same independently calibrated implementation used by the affine researcher. The full convolution expansion allows earlier stems where two or more unknown signs occur in a coefficient.
