# Claims audit

Read-only audit performed against pinned math-work registry snapshots. No claims or remote mutations were performed.

## Snapshot inputs

- Main guide commit: 1491852f67150a3f84452dc89c6ef22d8de46cb0.
- agent-operations head: 87a2ad64df208d1b3db2be8736ac8826f837abb9; CONTROL blob: 0916ca9d7d5ff86a7a3e58e876c6523465c45d83; revision 259.
- math-fleet-control head: acf5cf2ae3f37fb012198c3749678b5ab8d930c4; CONTROL blob: 96774a5530927bb5d4ca1b7def9c6ba80d68152b; revision 1692.
- Exact bytes in operations-CONTROL.json, legacy-CONTROL.json and agent_claims.py were independently verified against their Git blob SHA. These files can be passed to the planner after refreshing remote heads.

## Worker lane availability

There were 96 remote branches. The highest lane integer was 14. w12 is research/math-fleet/w12-justin-20261204. w13 was SELECTING; w14 owns MagicSquares.exists_semi_magic_square_cubes. Next unused integer was w15, subject to immediate remote refresh.

w13 is screening Erdos647.erdos_647 and Erdos32.erdos_32. It excluded Erdos661 due to open upstream root-reduction PR187125. Treat those three families as unavailable for this selection until a live audit resolves them.

## Prize-family overlap

Of the candidate families supplied by root, existing registry families are Erdos142, Erdos30, Erdos1135, Erdos7 and Erdos1052. Erdos30 is a whole-root research record; the others include exact descendant obligations. Family-level avoidance is conservative and prevents parallel work on the same problem.

Other externally recorded prize/research aliases: JSP-000899 = Erdos1082.erdos_1082.parts.i (w05), JSP-000550 = Erdos677.erdos_677 (w12 / issue59), JSP-000801 = Erdos963.erdos_963 (issue96). JSP-000801 is unrelated to Erdos801.

## Additional exclusions outside older registries

w11 owns oeis-a164735.R1.H2.R1.H1 and has official-checked/pending targets oeis-a164735.R1.H2.R1.H2, oeis-a261176.R1.H2, oeis-a220947.R1.H1 and mo-344265.R1.H1. oeis-a261177.R1.H2 is held behind another author's PR187543. w14 owns the complete cube-square target. Issues62 and84 cover MO489584 and the distinct A071324/A382837 source questions.

## State precedence and publication cautions

Many w01-w10 STATE files preserve historical active_target fields. Operations is newer: oeis-a214294 is owned by the w03 continuation, mo-489584 is active in a newer independent lane, and mo-316208 has current scoped support. Do not adopt work based only on an expired old lease.

W11's publisher-ready markers are already associated with signed receipts15117,15118,15208,15209; do not resubmit. W03 MO474969 has proposal PR189032 open awaiting catalog admission; no official root proof receipt or canonical acceptance is established. W10 MO341854 remains under existing upstream PR177886 and W02 MO387302 under PR179310. Operations stores the existing signed receipt URLs for the other submitted targets. READY_FOR_PUBLISH and local accepted-checker labels do not establish upstream merge.

Operations phase counts: {"complete":15,"work":28,"blocked":43,"submitted":18}. Legacy stage counts: {"official_checked":31,"kernel_checked":17,"accepted":18,"research":27,"no_record":16,"submitted":5}. No stale completion state was mutated; independent upstream canonical audit is required before cleanup.

## Current protocol

Read ORCHESTRATION.md, record a unique run ID, use exact target ownership and expected-head compare-and-swap on agent-operations, and also recheck legacy leases/publication intents. Renew active ownership while working. User's current unlimited-lane/priority instructions supersede older ten-worker and backlog-preference guidelines, but not competing ownership or publication integrity.

New dynamic source directory is research/lefttosolve/<exact-target>. The user's requested worker branch convention and current fleet publisher still support research/math-fleet/workers/wNN/runs/<run> with exact Lean source, raw official verdict and publisher-ready.json. Use exact proof hashes, allowed axiom audit, immutable checker receipt and independent same-byte review. Live signed queue is the documented primary publication route when live, with batch PR fallback in shadow mode. Preserve existing filings.

## Files

- claim-audit-summary.json: all operations records, compact legacy target records, branch heads and newer-lane exclusions.
- snapshot-metadata.json: exact head/blob/pinned planner metadata.
- operations-CONTROL.json and legacy-CONTROL.json: full exact registry bytes.
- agent_claims.py: unchanged current main planner.
- branches.json: all observed remote branches.
- issue-summary.json: open math-work issue/PR index for claims and publisher tasks.
