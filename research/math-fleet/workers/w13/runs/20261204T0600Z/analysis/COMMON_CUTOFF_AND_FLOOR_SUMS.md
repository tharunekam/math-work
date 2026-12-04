# Common-cutoff exactness and the limit of termwise floor estimates

## New proved comparison

Write `P(n,K) = sum_{k=1}^K tau(n-k)` for the actual divisor mass. Let

\[
B^2<n-K\le(B+1)^2,\qquad K\le B,
\]

and count **every** positive divisor at most B at each predecessor:

\[
A(n,K;B)=\sum_{k=1}^{K}\#\{d:1\le d\le B,\ d\mid n-k\}.
\]

Then the following exact identity holds:

\[
\boxed{P(n,K)=2A(n,K;B)+\varepsilon,\qquad
\varepsilon=\mathbf1_{(B+1)^2<n}.}
\]

In particular, the common cutoff loses at most one divisor over the entire
window. This is a new comparison theorem, not a lower bound for the mass.

**Proof.** Fix a predecessor m in the window. Pair each divisor d at most B
with m/d. The two sides are disjoint because B²<m, and the complementary map
is injective. An unaccounted divisor has both factors greater than B. If
these factors are unequal, their product is at least `(B+1)(B+2)`. But

\[
m\le n-1\le(B+1)^2+K-1<(B+1)(B+2).
\]

Thus both factors must equal B+1, and the only unaccounted divisor is the
central divisor of the square `(B+1)^2`. There is at most one occurrence of
this square in the window. The assumed upper bound on n−K puts it in the
window exactly when it is below n. If `n-K=(B+1)^2`, it is correctly counted
at shift K whenever K is positive. For K=0 the correction is zero.

`CommonCutoffMass.lean` proves the thin-strip factor lemma, exact divisor-card
identity, exact window identity with a square-shift cardinality, cardinality
at most one, explicit indicator formula, and the resulting two-sided bound.
The strict checker exited zero in 4.36169625 seconds for source SHA-256
`bba2f399941870e3baf610365a1458f4fc1c0157614ea20988b93a00c5f5acff`.
All seven printed axiom closures contain only `propext`, `Classical.choice`,
and `Quot.sound`. The exact command, version, repository pins, unchanged
source hash, stdout, and stderr are in the adjacent receipt. The stderr
contains only the runtime wrapper's informational startup line.

## Relation to the full strengthened packing quantity

Take the maximal strict cutoff `B=floor(sqrt(n-K-1))`, and assume
`K²<n-K`, so K≤B. For d>K there is at most one multiple of d in the K
predecessors; it occurs precisely when `0<n mod d≤K`. Therefore the quantity
in the research question is exactly

\[
S(n,K)=
\sum_{k\le K}\#\{d\le K:d\mid n-k\}
+\#\{K<d\le B:0<n\bmod d\le K\}=A(n,K;B).
\]

This equality concerns the full admissible divisor set. An arbitrarily
selected smaller pack can lose more mass and does not inherit the exactness
claim.

The exact mass-excess test is consequently

\[
4S(n,K)+2\varepsilon>K(K+5).
\]

The uncorrected strengthened test is equivalent unless the central square
occurs and `4S=K(K+5)`. Indeed K(K+5) is even, so the only even threshold
between 4S and 4S+2 is 4S itself. This exceptional equality also forces
`K mod 4` to be 0 or 3. Keeping the square correction removes this entire
comparison loss. These arithmetic corollaries are ordinary deductions from
the compiled identity; they are not additional claimed compiled declarations.

Thus a substantially stronger uniform estimate for the complete packing
quantity would also be a substantially stronger uniform estimate for the
actual short-window divisor mass. There is no large hidden loss in the
complementary pairing at logarithmic window lengths.

## Exact floor sum and a rigorous limitation of its usual lower bound

Changing the order of counting gives the elementary identity

\[
S(n,K)=\sum_{d=1}^{B}
\left(\left\lfloor\frac{n-1}{d}\right\rfloor-
\left\lfloor\frac{n-K-1}{d}\right\rfloor\right).
\]

Let `H_B=sum_{d≤B}1/d`. Estimating each floor difference separately yields

\[
S(n,K)>K H_B-B.
\]

**This particular error estimate cannot force the required packing excess
for any positive K≤B, even after integer rounding.** Here is a quantitative
proof, rather than an asymptotic objection. The elementary estimate
`H_B≤sqrt(B)+1` gives

\[
K H_B-B\le K\sqrt B+K-B
=\frac{K(K+5)}4-
\left(\left(\frac K2-\sqrt B\right)^2+\frac K4\right).
\]

For K≥4 the proposed lower bound is at least one unit below the target, so
rounding S to an integer cannot produce strict excess. For K=1,2,3, the
quantity `K H_B-B` is nonincreasing for B≥K, and its maximum at B=K is,
respectively, 0, 1, and 5/2; these also fail to force the required integer
thresholds. One elementary proof of the harmonic estimate is to telescope
`1/d≤sqrt(d)-sqrt(d-1)` for d≥4 and check the first three terms.

The other termwise bound, replacing each difference by `floor(K/d)`, also
cannot force excess: for B≥K it sums to `sum_{k≤K}tau(k)`, and the already
proved bound `2tau(k)≤k+2` gives
`4 sum_{k≤K}tau(k)≤K(K+5)`.

These conclusions delimit two specified estimates. They do not rule out
an argument exploiting correlations between moduli, the relation n≈B², or
additional necessary conditions on a candidate.

## What arithmetic-progression averages actually give

There is a useful exact average calculation for a **fixed** cutoff B.
Let W>0, let n=Wt range over T consecutive values with n>K, and put
`g_d=gcd(W,d)`. The congruence `d | Wt-k` is soluble exactly when `g_d | k`;
in that case it specifies one residue class modulo `d/g_d`. Counting this
class gives

\[
\left|\frac1T\sum_t A(Wt,K;B)-
\sum_{d\le B}\frac{g_d}{d}\left\lfloor\frac K{g_d}\right\rfloor\right|
\le\frac1T\sum_{d\le B}\left\lfloor\frac K{g_d}\right\rfloor
\le\frac{KB}{T}.
\]

Over a complete common period the error is zero. If W divides K, the mean
term is exactly K H_B. In general its deficit from K H_B is exactly

\[
\sum_{d\le B}\frac{K\bmod g_d}{d}.
\]

This proves an average over the progression `n≡0 mod W`. It does not give a
pointwise lower bound, and it does not remain an average formula after
conditioning on simultaneous primality of selected cofactors. The cutoff
is fixed throughout this averaging statement; replacing it by a changing
square-root cutoff requires a separate comparison.

For W=360360, the known prime-cofactor constraints select a much thinner
subset than the full progression. Counting congruence classes uniformly
does not prove that this subset inherits the same mean, still less that
each of its members satisfies a lower bound. No independence assumption
about those prime forms is used or justified here.

## Remaining analytic requirement

Write the exact floor sum as `S=K H_B+E(n,K;B)`. At a proposed scale
`K≈c log n`, with 0<c<2 and B≈sqrt(n), the threshold lies below the main
term by approximately

\[
\frac{c(2-c)}4(\log n)^2.
\]

A sufficiently strong **pointwise** lower bound on E at every remaining
candidate would therefore suffice. The termwise estimate only gives E>−B,
and the exact averaging calculation controls a mean rather than the
individual discrepancy. The new pairing identity does not supply this
missing cancellation. No such uniform estimate, witness, or full-root
exclusion has been proved in this note.
