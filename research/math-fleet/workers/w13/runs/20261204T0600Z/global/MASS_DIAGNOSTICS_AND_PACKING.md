# Sparse mass diagnostics and a verified divisor-packing lemma

The useful final criterion includes **all actual small divisors at every
shift**, as well as the selected large divisors. It succeeds at all 17 sparse
endpoints tested here. The four failures described below belong only to an
earlier version that discarded those baseline contributions; they are not
countermodels to the strengthened criterion.

## What was tested

These computations diagnose proposed sufficient criteria. They do not extend
any claimed interval of root exclusions, establish a density estimate, or
support a uniform assertion about all large endpoints.

The reproducible script `mass_diagnostics.py` selects the first three multiples
of `360360` near each of the fixed anchors `10^6`, `10^9`, `10^12`, `10^15`,
and `10^18` for which `n/d-1` is prime for `d=1,2,3,4`, subject to a cap of
50,000 tested multipliers per anchor. It also includes the fixed endpoint
`1420539120`, which has a later first failure. Selection is deliberately
conditioned on the first four prime-cofactor forms; it is not random sampling.

For each selected endpoint, it factors the last 256 predecessors, reconstructs
every integer from its listed factors, checks the factors with SymPy's
deterministic primality routine below `2^64`, and computes exact divisor counts.
The full factorization data, tool versions, selection transcript, and source
hash are in `mass_diagnostics.json`. These are integer computations, not Lean
proofs of each individual endpoint.

Every selected endpoint had a strict prefix-mass excess. The first occurred at
`K=5`, `6`, or `10`. For the three endpoints near `10^18`, the first mass excess
was already at `K=5`, and the greatest excess among tested windows occurred at
`K=16`, `24`, and `32`, respectively. Thus the sum criterion often simply
detects an early pointwise failure in this selected class; these observations
do not establish that it detects every possible endpoint.

A second, deeper diagnostic uses

\[
L=\operatorname{lcm}(1,\ldots,31)=72201776446800,
\qquad n=L\cdot161269=11643908285798989200.
\]

All six values `n/d-1`, `d=1,...,6`, are prime. The exact divisor counts at the
first seven shifts are `2,4,4,6,4,8,16`. Thus all six initial pointwise budgets
hold, but both the pointwise and mass criteria fail at shift seven:

\[
S(n,7)=44>42=7(7+5)/2.
\]

`smooth_mass_diagnostic.py` reproduces the endpoint calculation. Its optional
`--reselect` repeats the bounded selection procedure: among 200,000 multipliers
starting at the first multiple of `L` above `10^18`, this was the sole endpoint
with all six prime forms. That selection fact is not an exclusion claim about
the root problem. Complete predecessor factorizations are saved separately.

## A nontrivial sufficient packing criterion

Let `D` be a finite set of distinct positive integers. Suppose

\[
K<n,\qquad B^2<n-K,
\]

and every `d` in `D` satisfies

\[
K<d\le B,\qquad 1\le n\bmod d\le K.
\]

Each selected divisor belongs to precisely the predecessor at shift
`k=n mod d`. Since `d>K`, two distinct shifts in the window cannot represent
the same residue modulo `d`. For each individual predecessor, the selected
divisors and their complementary divisors are disjoint: selected divisors are
at most `B`, while a complementary divisor is greater than `B`, because the
predecessor exceeds `B^2`. Complementation is injective on actual divisors.

Partitioning the selected set by its shift and summing these pair bounds gives

\[
2|D|\le S(n,K).
\]

Consequently,

\[
4|D|>K(K+5)
\]

is a sufficient certificate of actual mass excess. Its verification requires
only cardinality, modular arithmetic, and a square inequality; it does not
require complete factorizations of the predecessors.

`DivisorPacking.lean` proves the arbitrary finite-set pairing lemma, the
residue-fiber packing bound, and this sufficient implication. It compiled
with exit status zero under the pinned toolchain. Only `propext`,
`Classical.choice`, and `Quot.sound` occur in the printed axiom dependencies.
The exact source hash, pins, command, and stdout are saved in its receipt.

This mechanism permits selected divisors growing toward the square root of
the endpoint. It is therefore outside the fixed-library and logarithmically
capped mechanisms whose limitations are formalized in `local-boundary`.
The existence of sufficiently many such divisors uniformly in large `n`
remains unproved.

## Exact strengthened form: retain the small-divisor baseline

For each shift `i+1`, supply any finite set `A_i` of actual divisors of
`n-(i+1)` that lie between one and K. Assume additionally `K<=B`. This set is
disjoint from the fiber of `D`, because every member of `D` exceeds K. Applying
the same pair bound to their union at each shift gives the stronger inequality

\[
2\left(|D|+\sum_{i=0}^{K-1}|A_i|\right)\le S(n,K).
\]

This exact arbitrary-baseline statement and its specialization to

\[
A_i=\{d:1\le d\le K,\ d\mid n-(i+1)\}
\]

are kernel verified in `DivisorPacking.lean`. A strict excess of four times
the quantity in parentheses above `K(K+5)` therefore certifies actual mass
excess. The source and matching receipt are bound to SHA-256
`d80ca2b86164311a34029b9f99a3b293906032ff8fdff38c82f0c4bb246331a2`.

Even the minimal choice `A_i={1}` adds K pairs and changes the criterion from
`4*card(D)>K(K+5)` to `4*card(D)>K(K+1)`. Retaining every available small
divisor is stronger. Their exact incidence sum is

\[
\sum_{d=1}^K\left(\left\lfloor\frac{n-1}{d}\right\rfloor-
\left\lfloor\frac{n-K-1}{d}\right\rfloor\right)
\ge\sum_{d=1}^K\left\lfloor\frac Kd\right\rfloor.
\]

The floor expression and universal lower bound are elementary integer facts;
the diagnostic script cross-checks both against direct small-divisor counts.
They are not additional compiled Lean claims in this file. The formal theorem
uses the actual finite sets, so it does not depend on an unproved conversion
to the floor formula.

`baseline_packing_diagnostics.py` verifies strengthened certificates for all
16 initial endpoints and the additional six-prime-form endpoint. At all 17,
the first strengthened certificate occurs exactly at the first actual mass
excess. None of these finite examples remains a failure of the strengthened
criterion. No inference of uniform success follows from that selected sample.

## Sparse certificates and complete finite failures of the stronger criterion

`divisor_packing_diagnostics.py` extracts explicit sets `D` from the 16 sparse
endpoints and verifies every selected divisor using ordinary integer arithmetic.
Twelve endpoints have a packing certificate among `1<=K<=128`.
Examples of the strongest extracted certificates are:

| Endpoint n | K | Number of selected divisors | `4*card(D)-K*(K+5)` |
|---:|---:|---:|---:|
| 19099080 | 9 | 33 | 6 |
| 1145224080 | 7 | 35 | 56 |
| 1000825305480 | 16 | 144 | 240 |
| 1000001352790440 | 24 | 350 | 704 |
| 1000000001467106640 | 16 | 318 | 936 |
| 1000000008297370080 | 32 | 333 | 148 |

The restriction `d>K` loses actual divisor incidences, so this certificate is
strictly stronger again than the mass criterion. There are complete finite
countermodels to a claim that it always succeeds on wheel candidates:

| Endpoint n | Actual first mass excess | Largest possible tested divisor |
|---:|---:|---:|
| 3243240 | 5 | 1800 |
| 52252200 | 6 | 7228 |
| 1026665640 | 5 | 32041 |
| 1420539120 | 10 | 37690 |

For each of these four endpoints, **no window K admits a packing certificate**
of the above form, even when every admissible divisor is selected. This last
statement is a complete finite integer computation, not a Lean theorem.

The exhaustive sweep is small and exact. For fixed `d`, write `r=n mod d`.
That divisor belongs to the maximal admissible pack precisely when

\[
0<r,\qquad r\le K\le\min(d-1,n-d^2-1).
\]

An interval-event sweep therefore counts the maximal pack for every possible
`K` in `O(sqrt(n))` integer operations. Every admissible divisor is at most
`floor(sqrt(n-1))`; for K at or beyond that bound the pack is empty. The script
`large_pack_sweep.py` checks all windows, finds no positive margin, and also
cross-checks the smallest endpoint by independently enumerating all pairs
`(K,d)` directly. Results and hashes are saved in `large_pack_sweep.json`.

Discarded small divisors explain this failure. The strengthened theorem above
repairs all four cases. The exact first repaired certificates are:

| Endpoint n | K | Number in D | Small-divisor incidence count | Strengthened margin |
|---:|---:|---:|---:|---:|
| 3243240 | 5 | 6 | 10 | 14 |
| 52252200 | 6 | 6 | 14 | 14 |
| 1026665640 | 5 | 6 | 10 | 14 |
| 1420539120 | 10 | 18 | 27 | 30 |

Here the margin is `4*(card(D)+small_count)-K*(K+5)`.
For these four certificates, the universal floor baseline equals the exact
small count. The pair-only baseline repairs the first and third endpoints,
but not the other two; the complete small baseline repairs all four.

The universal small-divisor lower bound has order `K log K`, which does not
by itself reach the quadratic budget at a growing logarithmic scale. No new
uniform lower bound for the remaining large-divisor contribution is proved
here. This missing analytic input, rather than the repaired finite misses,
is the unresolved limitation of the route.

## Why an infinite counterfamily is already a strong goal

On endpoints divisible by `360360`, surviving only the first two summed
budgets forces a pair of prime values. At `K=1`, the count at `n-1` is at most
three. Since `n-1` is congruent to seven modulo eight, it cannot be a square;
an integer greater than one with at most three divisors is prime or a prime
square. Thus `n-1` is prime and its divisor count is two.

At `K=2`, the summed bound then gives `tau(n-2)<=5`. Write
`n-2=2q`, where `q=n/2-1` is odd and greater than one. Coprime
multiplicativity gives `tau(n-2)=2*tau(q)`, so `tau(q)<=2`, forcing q prime.
The other prime is `n-1=2q+1`.

Thus arbitrarily large all-prefix mass countermodels on this wheel would in
particular prove arbitrarily large primes q with `2q+1` prime. No theorem
establishing such an infinite family is supplied by these diagnostics. This
is an ordinary mathematical implication here, not a separately compiled Lean
claim.
