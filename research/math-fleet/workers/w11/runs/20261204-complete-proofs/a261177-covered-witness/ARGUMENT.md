# A261177: complete order-20 lower-bound witness

## Exact registered target

The existing canonical leaf `oeis-a261177.R1.H2` asks for an injective function
`Fin 20 × Fin 20 → Fin 400` whose labels, after adding one, have Delacorte value
at least **51095165**. The supplied 20×20 matrix attains **51095165 exactly**.
It is a permutation of 1,…,400. This is a complete solution of that leaf once
Lean's official checker accepts it. It proves a lower bound; the original
root's asserted maxima and remaining upper-bound leaf are not proved here.

## Provenance and missing source explanation

The matrix is credited to **Markus Sigg**, originally submitted on
30 November 2015 at 11:22. On 14 June 2017, Hugo Pfoertner (`yae9911`) republished
it on the public dxdy forum after it was removed from the contest final report:

https://dxdy.ru/topic88308-360.html

The exact matrix, source URL, attribution, and original HTML SHA256 are preserved
in `evidence/witness.json`.

The surviving contest report's largest order-20 value was 51093689, which fell
1476 short. A bounded local optimizer was attempted before the exact earlier
record was located. That optimizer did not supply this matrix, and no claim of
a new numerical record is made.

## Exact mathematical and Lean certificate

For a row-major cell index i, let b[i] be its displayed label minus one. Every
number from 0 to 399 occurs once. The second array in the Lean file is its
inverse: `inv[b[i]] = i` for each i in `Fin 400`. The proof draft uses this finite identity
to establish injectivity. Composing b with `finProdFinEquiv` gives the required
function from grid cells to `Fin 400`.

The original canonical `val` definition is evaluated by `decide +kernel`.
It sums all ordered pairs, uses integer squared distances and their natural
casts, and divides by two. Diagonal terms vanish; off-diagonal terms occur in
symmetric pairs. The independent direct unordered-pair sum is 51095165, so
the ordered sum is 102190330.

A second independent arithmetic computation uses

    gcd(a,b) = sum_{d|a,d|b} phi(d).

For the positions of labels divisible by d, let m be their number, S the sum
of their position vectors, and Q the sum of squared position norms. Their
contribution is `phi(d) * (m*Q - ||S||²)`. Summing these 400 contributions again
gives 51095165. Both computations and the permutation check are recorded in
`evidence/arithmetic-validation.json`; they are not official Lean receipts.

## Eligibility and status

The exact unmodified canonical static lint accepts the proof. Official Lean
acceptance is still pending. A broad GitHub search returned no open PR, but
the parent's subsequent official desk claim returned HTTP409 `proof_pending`.
No lease was acquired. The exact earlier filing was identified as upstream PR #187543 by UberMetroid.
Publication remains held; this independent proof and source evidence are retained
for verification. Do not publish a duplicate or mark the target complete upstream
without reconciling that existing intent.
