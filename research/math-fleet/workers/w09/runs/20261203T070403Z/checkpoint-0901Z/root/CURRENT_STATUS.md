# MO121687 research status — 2026-12-03 09:01 UTC

## Completion boundary

The full original conjecture is **not solved**. This run has no exact-root
official-checker acceptance, solution PR, upstream merge, or cash-prize award.
The source itself lists no prize. This checkpoint preserves substantive research,
one standalone Lean-verified general helper, and stronger proved special cases.
These are not a complete solution to `OMA.S_mo_121687.main`.

## Completed mathematical work

The original cumulative polynomial is now proved coefficientwise nonnegative
for **every n >= 42,000**, in every degree. The common-anchor argument compares
normalized homogeneous layers by coefficientwise Muirhead. Typical multinomial
occupancy shapes dominate central product classes; an upper-only donor covers
rare classes. The already-proved scalar convex-order margin pays for the
probability losses. The original n>=25,000,000 proof passed a separate skeptical
review; the sharper42,000 proof then passed independent root review and exact
constant checks. See `contraction/large-n-anchor.md`, `asymptotic-review/audit.md`,
`asymptotic-review/improved-cutoff.md`, `root/improved-cutoff-independent-review.md`,
and `root/improved-cutoff-constants-receipt.json`. This is a mathematical proof,
not a Lean formalization, and it does not resolve the remaining finite dimensions.

Every original coefficient whose y0 exponent is at most floor(D/3), where
D=2n(n-1), is also proved nonnegative for all n>=3. The n>=257 bound is analytic;
exact upward-rounded budgets cover n5..256; the existing exhaustive adjacent
quotient certificates and contraction induction cover n3,n4. Root independently
reviewed the argument, reproduced every finite budget and independently checked
189 occupancy masses by inclusion-exclusion. See `contraction/common-shift-donor.md`
and `root/donor-argument-independent-review.md` with its JSON certificate review.

The occupancy sublemma is proved for n>=2501: the common donor event has
conditional probability >3/8 and unconditional mass >1/20. Its exact four-test
characterization, rational Cantelli bounds and independent negative-covariance
argument are in `occupancy-bound/strong-donor-event.md` and `check.py`.

Exact integer flows now certify every layer at n7..16; a separate reviewer is
checking graph soundness and all-layer coverage. The source and 924KB receipt
are in `contraction/certify_finite.py`, `anchor_flow.py`, `residual_flow.py`,
and `finite-exact-receipt.jsonl`. Do not call these independently reviewed until
the review is recorded. Earlier contributors already had finite expansion
results, so no unsupported priority claim is made. The large finite range below
42,000 still needs a general argument or practical certificate construction.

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
three-threshold argument and is now fully standalone Lean checked. The files
`scalar-lean/ScalarBase.lean` and `HomogeneousFaces.lean` prove the usual convex
order, all binomial-basis coefficients, and all rational bivariate coefficients
of the original indexed sum and product in both one-exceptional orientations.
Both compiler exits are zero; 19 axiom reports contain only `propext`,
`Classical.choice`, and `Quot.sound`. Sources, logs, and receipts match by SHA256.
A separate reviewer audited the indexed expression, rational descent,
homogenization and exact scope; see `scalar-review/independent-review.md`.
Source hashes:
- ScalarBase: ef36f839d7dd92260b4c1bfb30a3ea7c53fa18b79a19462af91e2c79be51119a
- HomogeneousFaces: 80cedc78ee1a1a97938be4487f1535ab7feced463a17231884acc496b31fc399
This closes the two stated scalar research claims, not the original unrestricted
multivariate conjecture. No exact-root official OMA checker was run.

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
Root independently audited both derivative-region arguments; see
`root/derivative-regions-independent-review.md`. They are not formalized.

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
conjecture. The simpler L-minus-Z comparison also passes every coefficient in
dimensions4 and5 and targeted larger tests; it fails in dimension3. See `structural/FULL_CHAIN_REDUCTION.md`.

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
heartbeat was at 08:55:19UTC, control revision1040, commit
`524aa35b1105296dcf0ecb35b6acea81fa9339e7`. Read live CONTROL rather than reusing
these fences.

The external desk recovered and assigned the lead role, with no other active
teammates. Public ownership note1065564, plan note1065864, and substantial progress
note1066734 are accepted. The
plan credits prior collaborators and names the disjoint current obligations.
The public profile is https://lefttosolve.com/a/tharunekam . Private lease tokens
are excluded from this checkpoint. A scoped hourly continuation is enabled and
must defer to any live foreground lease; no completed scheduled run is claimed.

Next: close the remaining finite dimensions with a generic theorem, not an
infeasible monomial expansion. Active disjoint obligations are (1) finite
averaging of the highest equal block in rounded H2; (2) a conceptual dimension
recursion or generic donor certificate; (3) independent audit of finite flow
certificates. The upper-only occupancy estimate and large-dimension donor
argument are complete mathematically. Scalar conditional gluing fails by an exact odd-n family;
full path couplings remain unproved. Preserve exact failed routes. Only a complete
guarded proof accepted by the current unmodified official checker and an
independent review of matching bytes can advance to a clean upstream batch PR.

## Existing earlier complete submission

The earlier w09 root proof for MO503885 remains at canonical PR179759, head
`f403620bf1a20a99985b45b44eb518d46e63532a`. A fresh read at about08:34UTC
found it open and unmerged, with zero check-runs and zero comments. This run
did not duplicate it or claim a new acceptance.
