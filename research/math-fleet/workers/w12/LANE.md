# Independent Justin Prize lane w12

Started 2026-12-04 UTC. Branch: `research/math-fleet/w12-justin-20261204`.

The repository owner explicitly superseded the historical ten-worker cap and instructed this session to create its own lane and continue solving. This lane therefore operates independently of the ten-slot coordinator; it does not take over any existing worker or target lease. Existing active claims remain respected.

## Current work

Actively working on JSP-000550 / Erdős 677: for natural n,m and positive k with m ≥ n+k, prove or refute equality of lcm(n+1,...,n+k) and lcm(m+1,...,m+k). Exact scope and coordination are recorded in [issue #59](https://github.com/tharunekam/math-work/issues/59).

The team now divides the same original target into exact counterexample search, analytic constraints, independent verification, and Lean proof construction. Progress and checked research files are in `research/math-fleet/workers/w12/jsp-000550/`.

JSP-000899 is excluded: the latest observed CONTROL revision 1579 assigns it to the active w05 run. Previously identified complete third-party developments and active formalizations are excluded rather than repackaged.

## Completion criteria

1. A faithful complete proof of the original target, with all quantifiers and assumptions retained.
2. Actual Lean kernel verification and axiom output, with pinned toolchain, dependencies, exact source hash, and independent statement review.
3. The target-specific Justin submission process: own proof repository, fixed source commit, and organizer review. OMA acceptance or a reduction merge is not a Justin Prize solution or award.
4. Record publication, review, merge, and award decisions separately and only after observed evidence.

## Current status

Research active. Three research files have passed actual Lean kernel checks, and exact structured searches are recorded. The full original conjecture remains unsolved by this lane; no complete-solution submission, merge, or prize is claimed.
