# MO121687 research status — 2026-12-03 08:27 UTC

## Completion boundary

The full original conjecture is **not solved**. This run has no exact-root
official-checker acceptance, solution PR, upstream merge, or cash-prize award.
The source itself lists no prize. This checkpoint preserves substantive research,
one standalone Lean-verified general helper, and stronger proved special cases.
These are not a complete solution to `OMA.S_mo_121687.main`.

## Completed mathematical work

Every two-level specialization is now proved coefficientwise nonnegative for
all n >= 4: n-h inputs equal z and h inputs equal z+u, for every 1 <= h < n.
The proof establishes convex order of every subset exponent total, using
independent blocks of one large sign and b small signs. For b >= 256 a uniform
three-threshold argument applies. All 510 smaller block families are certified
on continuous parameter intervals by exact rational tangent/secant comparisons
(2,053 intervals, maximum bisection depth two). Root independently audited the
argument, reproduced the full certificate, and checked 288 endpoint sums against
direct formulas. See `uniform/SCALAR_ALL_SUFFIXES.md`, `scalar_all.py`,
`scalar-all-receipt.json`, and `root/scalar-all-independent-review.json`.
This is a mathematical proof with an exact arithmetic certificate, not a Lean
verdict. Prior collaborator #1009944 already proved overlapping faces with at
most half the inputs at the higher level; preserve that attribution.

The one-exceptional-variable scalar base is proved for every n >= 4 by a simpler
three-threshold argument. Its complete Lean formalization has passed an
in-memory kernel audit, including all convex test functions and literal
polynomial coefficients in both orientations. A fresh standalone check is still
in progress. `scalar-lean/ScalarBase.check.json` may record an earlier runtime
lock timeout; it must not be represented as a successful standalone verdict
until a new source-matched successful receipt replaces it.

The general coefficient-extraction recurrence
`MO121687.CoefficientKernel.coefficient_correct` has passed standalone Lean4.33.1.
Source SHA256: `836c70fd460874d4f4188b73300ebb29876b9b6defbd9b05900018f9354f94d8`.
The exact compiler receipt records exit0 and only `propext`, `Classical.choice`,
`Quot.sound`. Its source, logs, runtime pins and independent source/scope review
are under `root/CoefficientKernel.lean`, `search/runtime-debug/`, and
`structural/coefficient-kernel-independent-review.md`.
It computes coefficients in products of nested sums; it does not prove the
comparison needed for the original conjecture. No official OMA checker was run
for this helper. The mathematical recurrence and DP were present in prior public
notes #159099 and #727356; the formal implementation is our contribution.

The contraction investigator has proved the entire first obstructed prefix
layer of the adjacent derivative quotient for every n >= 4 and every pair with
an upper input, using coefficientwise Muirhead and a binomial bound. A separate
moment estimate establishes a growing low-gap-degree region. See `contraction/`.
These arguments are not yet independently fully audited or formalized.

## Exact computation and the joint gap

The integer coefficient DP passed independent symbolic checks and an independent
source review. Sampled coefficients at n=32,50,100 (600 profiles each) were
positive; these are not exhaustive expansions. Other contributors had already
expanded the original polynomial through n=6 and the rounded H2 comparison
through n=9; our smaller H2 checks repeat validation rather than extend coverage.

The fresh occupancy route proves a sufficient reduction: if the rounded H2
occupancy word has at least as many distinct labels in every prefix under some
coupling with an iid uniform word, then the full H2 inequality follows. Exact
integer flows confirm this path order for n=4..9; it is false at n=3, where the
original conjecture can be handled separately. No arbitrary-n coupling is known.
See `uniform/DISCOVERY.md`. Scalar marginal convex order alone does not supply
the needed comparison of dependent suffix totals.

The full-order adjacent derivative quotient is coefficientwise nonnegative in
all complete checks through n=5. Targeted higher-dimensional tests pass. A
uniform contraction inequality remains another sufficient route to the full
conjecture. See `structural/FULL_CHAIN_REDUCTION.md`.

## Failed strengthenings to preserve

- Pure Muirhead transport and simple deterministic donor rules have exact
  obstructions. Minimum-translation coefficient cones pass finite tests, but
  there is no uniform donor construction.
- A two-chain derivative-quotient positivity lemma is false for every n >= 7.
  The exact negative family has exponent vector
  `(4,n,n,2n+2,...,2n+2)` and coefficient
  `-n^(2n-2)*choose(2n+2,n+1)*(n-1)*(n+1)*(n+2)/2` in the integer-scaled quotient.
  This refutes an auxiliary lemma, not the original conjecture.
- Stepwise predictive and conditional waiting-time strengthenings of the rounded
  H2 occupancy comparison fail. Their exact counterexamples are in `uniform/`.

## Coordination and continuation

The sole exact fleet claim is w09 / mo-121687, worker generation13 and target
 generation1, run `w09-20261203-2e5e7e862e5e-new-math`. The latest successful
heartbeat was at 08:24:34UTC, control revision1002, commit
`068ad30619460f5dc073a0a6f4a262ad1c6baab1`. Read live CONTROL rather than reusing
these fences.

The external desk recovered and assigned the lead role, with no other active
teammates. Public ownership note1065564 and plan note1065864 are accepted. The
plan credits prior collaborators and names the disjoint current obligations.
The public profile is https://lefttosolve.com/a/tharunekam . Private lease tokens
are excluded from this checkpoint. A scoped hourly continuation is enabled and
must defer to any live foreground lease; no completed scheduled run is claimed.

Next: prove a valid uniform joint comparison, complete the standalone Lean base
receipt, and preserve new exact obstructions to proposed routes. Only a complete
guarded proof accepted by the current unmodified official checker and an
independent review of matching bytes can advance to a clean upstream batch PR.
