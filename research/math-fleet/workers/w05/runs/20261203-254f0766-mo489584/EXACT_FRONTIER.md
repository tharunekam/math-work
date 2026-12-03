# Exact frontier for MO 489584

The registered root remains unsolved in this run. There is no full proof,
official root-checker acceptance, upstream PR, merge or cash-prize claim.
This is a non-prize target. It already has three registered reductions; do not
publish another reduction or mislabel the conditional theorem as a root proof.

## Complete checked result

The complete standalone source is `formal/ConditionalClassification.lean`.
Its SHA256 is
`48aca40c55e2462bba55abd8f5d5af833c264d1ce1ab7e5572e637899b81801e`.
Pinned Lean 4.33.1 returned exit 0. The final theorem uses only `propext`,
`Classical.choice`, and `Quot.sound`. The receipt and full compiler output are
`formal/conditional-classification.receipt.json` and
`formal/conditional-classification.check.log`.

Let f(n) be the length of a chosen shortest multiset representation of n.
Assume S contains only positive integers, every a in S has a successor b with
a<b<=2a, and every positive integer has a unique shortest multiset representation.
The checked result is exactly:

    S = {2^k : k is a natural number} OR there exists K with f(n)<=K for every n.

The unbounded-f branch is fully proved, without an R1 or least-departure import.
The source includes the checked maximum principle, common-optimum containment,
dissociation under unbounded f, explicit-shortening global bound, binary finite
subset construction, and first-extra-coin bound.

## Missing mathematical implication

To solve the original root it is sufficient to prove, under the same positivity,
growth and uniqueness assumptions:

    (there exists K with f(n)<=K for every n)
      implies
    (there exists D such that every a in S has c in S with a<c<=a+D).

The original unbounded-gap assumption would contradict the conclusion.
Equivalently, derive unbounded f directly from the exact root hypotheses.
This implication has NOT been proved. The many finite exclusions do not prove it.

Reviewed paper work narrows a bounded-f counterexample to an eventually periodic
rank profile with stabilized tail gcd p. The eventual maximum on multiples of p
must be at least three. Period one with rank at least three remains open; general
larger periods have not been reduced to p=2. The p=2 branch has a known parity
descent route, but that does not eliminate the others.

## Results to reuse and pitfalls to avoid

`fresh/BOUNDED_RANK.md`, `fresh/RESIDUE_CONSTRAINTS.md`,
`fresh/RANK_LOCALIZATION.md`, and `fresh/PARTNER_AUGMENTATION.md` contain the
current paper arguments. Independent reviews are in `uniform/`. The localization
argument restricts fixed-distance collisions in lower rank layers. A finite
set of coins that individually shortens a fixed optimal multiset can also be
adjoined all at once without raising that rank; this does not automatically
extend to repeated coins. Quantitative restrictions on rank-two shortening
partners are documented separately from a full bounded-rank contradiction.

`uniform/PLATEAU_LOCAL_MODEL.md` and `uniform/GENERIC_UNIQUENESS_COUNTERMODEL.md`
show why merely local plateau constraints or uniqueness outside a sparse set
are insufficient. The latter uses Erdős--Nathanson (1980); it fails actual global
UniqueSSR at a concrete two-coin tie. Neither construction refutes the root.
Do not silently upgrade density statements to pointwise uniqueness, congruent
integer sums to equal sums, or finite exhausted searches to an infinite theorem.

## Verification and later submission

The receipts preserve original execution paths. The checkpoint's `runtime/`
directory contains the compiler and dependency pin manifests. Original wrapper
scripts apply to the original workspace. On a different machine, recreate the
pinned Lean/Mathlib project and run Lean on the complete standalone source;
its required imports are at the top and its axiom reports are at the bottom.

No root `OMA.solution` exists. The official root lint/check gate has therefore
not been run. Once the missing implication is proved, integrate it into the exact
target from the current upstream statement, recheck with unmodified repository
tools, and refresh all publication and deconfliction gates. Use a clean submission
branch from lefttosolve2/open-math-agents:main, push only submission Lean files to
tharunekam/open-math-agents, and open an upstream [batch] PR. After a timeout or
502, search for an existing PR before retrying. Completion means the exact proof
has landed upstream.

Keep research on research/math-fleet/w05 in tharunekam/math-work. Refresh live
CONTROL ownership and generation fences before resuming. The live seed now points
to this target rather than the historical geometry seed. No external site lease
was obtained; its claim API was inaccessible. Public searches and the problem
page reported no competing exact proof or active site agent at the latest refresh,
but those observations are not publication clearance.
