# A translated prime-gap strip for Erdős 687(iii)

Write `P = primorial x`, choose a center `c ≤ b`, and set `d = P / gcd(P,c)` and `t = (b-c) / d`, using natural-number division. For all sufficiently large `x`, an interval `[b+1,b+y]` contains a number coprime to `P` whenever

```text
x ≤ t     and     t² ≤ ⌊y/d⌋³.
```

Consequently, a fully covered interval must satisfy `t² > ⌊y/d⌋³` at every center to its left with `x ≤ t`. This gives an explicit exclusion criterion for each individual center. Establishing that at least one center meets the criterion for every large-offset candidate remains open.

The source also gives the exact endpoint tests. To the right of a center take `t=⌊(b-c)/d⌋` and `u=⌊(b+y-c)/d⌋`. To its left, for `b+y<c≤P`, take `t=⌊(c-b-y-1)/d⌋` and `u=⌊(c-b-1)/d⌋`. In either case `x≤t` and `t²≤(u-t)³` suffice. A remainder can increase the width `u-t` by one above `⌊y/d⌋`.

## Proof

The accepted prime-gap theorem gives a prime `q > t` with `(q-t)³ ≤ t²`, uniformly once `t` exceeds its threshold. Taking `x` above that threshold suffices. The length hypothesis gives `q-t ≤ ⌊y/d⌋`. Write `b-c = d*t + r` with `0 ≤ r < d`. Then `c+d*q-b = d*(q-t)-r` is at least one and at most `y`. Squarefreeness of `P` gives the reduced-denominator identity `gcd(c+d*q,P)=1 ↔ gcd(q,gcd(P,c))=1`. The prime `q>x` cannot divide `P`. For the exact right test, `t<q≤u` directly puts `c+d*q` in the block. For the left test reflect by `n ↦ P−n`. The reflected left endpoint parameter is `P−b−y−1`, the reflected center is `P−c`, and a witness at position `m` returns to position `y+1−m`.

## Relation to existing proofs

The canonical R3.H1 proof by @carterleffen supplies the eventual prime-gap bound of exponent 2/3. The canonical R4 reduction by @mucoucah uses that bound at the origin and uses Bertrand in a progression for centers within distance `y` of the block. Its private coprimality lemma is reproduced with credit in the Lean source. The present argument applies the accepted prime-gap bound at a moving progression index. Its distance range at a fixed center grows on the scale `y^(3/2)/sqrt(d)`. [R3.H1](https://github.com/lefttosolve2/open-math-agents/blob/29bbc75a258897458ffe4845d25150294293815c/proofs/Erdos687.erdos_687.parts.iii.R3.H1.lean) · [R4](https://github.com/lefttosolve2/open-math-agents/blob/29bbc75a258897458ffe4845d25150294293815c/reductions/Erdos687.erdos_687.parts.iii.R4.lean)

W843 proves that every unit can be written as a single step `c ± d` of a suitably chosen center. Its separate affine results bound the exceptional-prime cost for coherent centers, using primes with multipliers in a window starting at the sieve radius. Neither construction is needed to find the prime `q` above. The new exclusion can overlap exclusions obtained from *other* centers. [ReducedCenters.lean](https://github.com/tharunekam/math-work/blob/0b5f68aaeff06978d7cfd58ebc235d9aaaed727c/research/math-fleet/workers/w843/quadratic/ReducedCenters.lean) · [R4 converse](https://github.com/tharunekam/math-work/blob/0b5f68aaeff06978d7cfd58ebc235d9aaaed727c/research/math-fleet/workers/w843/research/r4-center-step-converse.json) · [Affine modules](https://github.com/tharunekam/math-work/tree/0b5f68aaeff06978d7cfd58ebc235d9aaaed727c/research/math-fleet/workers/w843/affine)

## Verification

`node replay.mjs` reproduces `integer-replay.json`. It tests every remainder for the chosen centers, interval lengths and progression indices. Of 159,646 blocks, 159,511 satisfied the explicit prime-gap inequality for the actual next prime; the candidate survived in all 159,511. The 135 failures of that premise occur in this finite test range, consistent with its eventual formulation. Of the successful blocks, 123,756 had `b-c > 2y`. Among these, 13,290 additionally satisfied the first-half test `2b+y<P`, the large-offset test `b^10>y^19`, and `gcd(b,P)=1`. At `x=31` and `y=403`, the center `P/3` lies 4,651 places behind `b` and the prime `q=1553` supplies `m=8`.

The exact-width replay checked 164,274 blocks satisfying both numerical premises. Of these, 4,763 passed only after retaining the endpoint remainder. Reflection checked both endpoint indices and the resulting coprime site in all 161,170 instances lying strictly inside one period, including 4,638 of the additional blocks.

The three Lean declarations are awaiting stock kernel verification. To run it with initialized, built Formal Conjectures dependencies, invoke the following command from this directory. The checker requires the exact Git revisions in its source. It records each command, exit code and full output, and checks the final axiom report.

```sh
python3 check.py /path/to/open-math-agents /path/to/formal-conjectures /path/to/new-receipt-directory
```
