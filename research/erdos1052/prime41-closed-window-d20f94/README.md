# Exact first exponents in the closed Erdős 1052 Euler window

Let `x = h · 41^v · 2^(i−j)`, with `i,j` natural. Every integer shift occurs. For the inclusive interval `1 − 2^(−761) ≤ x ≤ 100006/100000`, the first positive exponent for `h = 1` is **1,047,649**. The first nonnegative exponent for `h = 5` is **806,816**. The witnesses use binary shifts **−5,612,834** and **−4,322,561** respectively. Both values lie strictly between **1.00005** and **1.00006**.

The preceding [strict-window theorem](https://github.com/tharunekam/math-work/blob/f1e592466e7e7a26fe5c2d98bf077f3d22be8e96/lemmas/RotationSectorBounds.lean) already gives both first exponents and witnesses for the open interval. The present proof includes both endpoints in the all-shifts exclusion and tightens the lower bound on the two explicit hits. The alternate power-cell computation independently validates the three rational comparisons used by the earlier rotation proof. This is a result about a necessary sector interval in the repeated-41 branch. The registered parent conjecture remains open.

## Replay

With the official Lean 4.33.1 release on PATH, run `bash replay.sh` in this directory. It compiles six source files in dependency order in an empty temporary directory, rejects warnings, and invokes the independent kernel checker on each module. These sources only import the Lean distribution. The two numerical endpoint declarations have no axiom dependencies. Both least-exponent declarations use Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.

The two top-level declarations are `Erdos1052.Prime41LogEnclosures.least_unshifted` and `Erdos1052.Prime41LogEnclosures.least_shifted`. Their predicate `EntersWindow` clears positive denominators using natural powers. The exclusions range over both dyadic shift indices. The predicate and theorem statements can be read directly in the final two Lean files.

Session `sess-20261208-2247-d20f94`.

The [signed rational power theorems](SIGNED-POWERS.md) use Lean’s `Rat` and `Int` to express exclusions, witnesses and minimality directly. The same note derives the error bound for an independent logarithm calculation.
