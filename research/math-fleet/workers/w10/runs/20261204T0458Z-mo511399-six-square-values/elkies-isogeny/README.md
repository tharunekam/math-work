# Seven exact isogeny pilots for MO511399

**No new witness was found.** These calculations do not solve MO511399 or
classify all integral points on any of the curves.

The construction is Elkies' rank-four K3 family as reproduced by Andrej Dujella
and Juan Carlos Peral, *Construction of High Rank Elliptic Curves*, page 6:
https://dujella.github.io/pdf/DujellaPeralConstruction.pdf .
We do not claim the source family, its sections, or its generic rank as new.

Put `a=(8t-1)(32t+7)`, `b=8(t+1)(15t-8)(31t-7)`, `A=a^2-8b`, and
`B=16b^2`. The source is `Y^2=X(X^2+A X+B)`. The map

```
u = X+A+B/X
v = Y(1-B/X^2)
```

has target `v^2=u(u-a^2)(u-(a^2-16b))`. Four displayed source sections
are checked by exact integer square roots before transport, and every image
is checked by direct substitution. We do not infer specialization rank from
the generic rank statement.

For each integer `t=2,...,8`, `pilot.py` forms the entire coefficient L1 ball
of radius 4 in these four image points and completes it under all rational
2-torsion translations. No coordinate is discarded by a bit-height cutoff.
There are 3,533 distinct finite abscissas across the seven pools, with
maximum coordinate height between 239 and 365 bits. Every target has a
different j-invariant from all 563 cached Rubinstein rows. The product of
its explicitly verified odd multiplicative-reduction primes is greater than
500,000, so its conductor exceeds the earlier Cremona corpus range.

For each of four choices of projective pole and both orientations, the
normalization test forms the following necessary graph. If the transformed
branch roots are `r1<r2<r3`, the marked values must lie above `r3`. Put
`v_i=x_i-r1` and `s=r3-r1`. Any common positive-integer normalization of two
marks requires `gcd_Q(v_i,v_j)>s`. Every one of the 56 resulting graphs has
zero edges. Thus no pair in any of these finite pools can supply common
positive integer inputs; in particular no six can.

`audit.py` independently enumerates all 321 signed Cartesian coefficient
vectors per curve (rather than the pilot's sign-quotient recursive traversal),
uses its own group addition implementation, verifies every curve equation,
and exactly matches all seven archived point sets. It independently checks
every graph pair with integer gcd/lcm arithmetic and trial-divides every
discriminant prime factor. As a positive control, the known five inputs
`1,4,24,97,17480760` for `(1,5,26)` give all ten graph edges in their original
chart. The `audit.json` receipt records these checks.

## Reproduction

From this directory, run `python pilot.py` and `python audit.py`. Python 3
and SymPy are required by the pilot. The audit uses only Python's standard
library. The sibling source/data dependencies and their exact hashes are
listed in `dependencies.json`; those files are included in this checkpoint.
The three small existing Rubinstein archives are preserved here for exact
replay, with their original download provenance. The earlier provenance
file's statement about not archiving raw data describes the earlier packet;
this checkpoint now includes these 59,897 cached bytes without a new download.

These are exact finite arithmetic receipts, not Lean kernel receipts or an
official LeftToSolve acceptance. The next research step must add a distinct
construction with credible integer-normalization structure.
