# Independent Justin Prize lane w12

Started 2026-12-04 UTC. Branch: `research/math-fleet/w12-justin-20261204`.

The repository owner explicitly superseded the historical ten-worker cap and instructed this session to create its own lane and continue solving. This lane therefore operates independently of the ten-slot coordinator; it does not take over any existing worker or target lease. Existing active claims remain respected.

## Current work

Selecting a complete original Justin Prize target with a tractable full proof and no actual competing full proof or active fleet claim. Three agents have disjoint screening ranges: JSP-000001–000350; JSP-000351–000700; JSP-000701–001072. These ranges are a division of read-only selection work, not a claim on all those problems. Exact target claims will be recorded in this lane's coordination issue before sustained proof development.

JSP-000899 is excluded: the latest observed CONTROL revision 1579 assigns it to the active w05 run. Previously identified complete third-party developments and active formalizations are excluded rather than repackaged.

## Completion criteria

1. A faithful complete proof of the original target, with all quantifiers and assumptions retained.
2. Actual Lean kernel verification and axiom output, with pinned toolchain, dependencies, exact source hash, and independent statement review.
3. The target-specific Justin submission process: own proof repository, fixed source commit, and organizer review. OMA acceptance or a reduction merge is not a Justin Prize solution or award.
4. Record publication, review, merge, and award decisions separately and only after observed evidence.

## Current status

Research active. No full solution, Lean acceptance, submission, merge, or prize claimed by this lane yet.
