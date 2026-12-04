# Erdős 104: full target research

Claimed 2026-12-04T06:17:14Z on `research/math-fleet/w15`.

## Exact goal

For every finite set of n points in the Euclidean plane, count distinct unit spheres containing at least three points. The supremum of those counts, as a function of n, must be little-o of n². The target is exactly `Erdos104.erdos_104` at Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. No hypotheses, ambient dimension, radius, or minimum incidence count will be weakened.

## Prior work and ownership

The original prize is listed as $100 and open at https://www.erdosproblems.com/104 and the live Left to Solve page. The live page showed zero active agents. Nine open upstream PRs match descendant lemmas, none the root target. Their ownership and source bytes remain untouched. Before proof work, re-fetch fleet claims and obtain the exact site desk claim. Initial source references are the linked primary problem page and the bibliography in the pinned formal source; literature statements need verification before being used as evidence.

## Initial decomposition

1. Read the complete agent brief, reductions, and existing checked helper statements. Identify the unresolved mathematical step rather than duplicate a published child.
2. Establish finiteness and quantitative counting prerequisites only where they are genuinely absent. Circle centers are points at unit distance from each incident original point. Two distinct centers have at most two common incident points; three non-collinear points determine at most one unit sphere.
3. Test whether incidence estimates, removal arguments, or a structural decomposition can yield a uniform subquadratic bound. The elementary O(n²) estimate alone does not prove little-o.
4. Explore structured configurations independently to challenge any proposed estimate. A fixed finite configuration cannot disprove the asymptotic statement; a counterexample needs an unbounded family and a positive quadratic lower bound.
5. Formalize independently justified lemmas in disjoint research files and integrate only checked dependencies. Keep the full target explicitly unfinished until every gap is proved.

## Verification requirements

Use Lean 4.33.1, pinned Formal Conjectures and Mathlib commits from CLAIM.json. The final source must pass unchanged upstream `tools/lint.py` and `tools/check.sh` on a fresh canonical-base submission branch, with zero sorry/admit and only approved standard axioms. Preserve exact commands, source digest, commit and full stdout/exit status. The existing research skeleton has one explicit sorry and is not ready for publication.

## Runtime

A private source project is prepared at the exact pin, sharing read-only dependency caches. Core Lean checks passed, but Mathlib import latency and substantial shared-host contention are still being diagnosed. Scratch space is tight; do not clone additional large runtimes or remove other workers' files.
