# A growing-window divisor-mass route

## Exact reduction

For `K<n`, define the actual divisor mass in the final K predecessors by

\[
S(n,K)=\sum_{k=1}^{K}\tau(n-k).
\]

If `n` satisfies the full Erdős 647 budget, summing the K individual
inequalities gives

\[
2S(n,K)\le K(K+5).
\]

Therefore any `K<n` with `2S(n,K)>K(K+5)` rules out `n`.
This is a **sufficient** exclusion criterion, not an equivalent reformulation
of failure of the full budget. The exact endpoint `60` demonstrates the
difference: its sole failing predecessor is `56`, but all 59 prefix sums
obey their summed budgets. At shifts 1 through 4 the counts are `2,4,4,8`,
whose sum 18 equals the summed budget `3+4+5+6=18`. Later prefix sums also
remain below their bounds. The Lean file proves the full all-prefix statement,
not merely the displayed first four terms.

Accordingly, a global disproof by this route requires some cutoff `B` and
both of the following independently proved statements:

1. Every `24<n<=B` fails the pointwise budget.
2. Every `n>B` admits a positive `K<n` with the strict mass excess above.

`DivisorMassRoute.lean` formalizes the implication from these two explicit
hypotheses. It does not establish either missing hypothesis. In particular,
it cannot assert the second statement with `B=24`, since `n=60` refutes it.

## Endpoint-dependent divisor incidences

For every `K<n`, exact double counting gives

\[
S(n,K)=\sum_{d=0}^{n-1}
  \#\{i\in\{0,\ldots,K-1\}:d\mid n-(i+1)\}.
\]

The contribution at `d=0` is zero, because every represented predecessor is
positive. The Lean definition uses membership in `Nat.divisors`; a separate
theorem proves its equivalence with the displayed divisibility relation
under `K<n`.

This count permits divisors depending on `n` and growing as large as `n-1`.
It therefore avoids the obstruction proved for a fixed finite divisor
library. It also involves no transfer of an obstruction between endpoints,
so the multiplicative-descent countermodels do not rule it out.

## The unresolved analytic task

One possible strategy is to control this incidence sum uniformly in windows
whose length grows slowly with the endpoint. A proposed scale is
`K = ceil(c log n)` for some fixed `0<c<2`, perhaps only after imposing all
already proved necessary congruence and prime-cofactor conditions on `n`.
No logarithmic scale or value of `c` is proved suitable here.

The motivation is only heuristic: the average order of the divisor function
over long intervals is logarithmic, while the budget sum is quadratic in
the window length. Uniform short-interval control at individual endpoints,
especially after conditioning on candidate arithmetic structure, is a
different and much harder claim. A long-interval average does not justify it.

Counting only divisors up to the window length supplies roughly
`K * sum_{d<=K}(1/d)` incidences before endpoint errors. At a logarithmic
window this gives a scale of `K log K`, below the quadratic budget. Thus
that elementary truncation cannot prove the desired excess. Any successful
argument must obtain additional mass from larger divisor pairs or exploit
candidate-specific arithmetic information. This identifies a concrete
missing theorem rather than providing a proof of it.

Arbitrary nonnegative weights could create other sufficient sum criteria.
However, allowing an unrestricted weight concentrated at a single shift
merely recovers the original pointwise test. A useful weighted strategy must
specify weights in advance or by a mathematically controlled rule and prove
a new uniform lower bound.

## Formal verification

`DivisorMassRoute.lean` compiled with exit status zero using the pinned Lean
4.33.1 / Mathlib toolchain. Its printed axiom dependencies are only `propext`,
`Classical.choice`, and `Quot.sound`. The receipt records the exact command,
source hash, repository pins, and raw stdout. This is internal mathematical
infrastructure, not an official upstream proof submission or a full solution.
