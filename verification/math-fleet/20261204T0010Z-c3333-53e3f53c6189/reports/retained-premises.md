# Retained C3333 prerequisites: local audit and checked certificates

**All 190 distinct saved local SAT leaves passed external certificate checking.**
The sequential batch made 189 fresh CaDiCaL runs and reused the already checked
`[-446]` antecedent once. Every raw trace was checked with pinned, unmodified
`drat-trim`, trimmed, and checked again against the exact same assumed CNF.
No leaf was unresolved or skipped. The batch finished in 96.513 seconds.

This is complementary verification of existing conditional clauses. It does
not assert a complete proof of A214294, a successful Lean trace computation,
an official checker verdict, or coverage of the other 39 budget orbits.
It changes no target lease, shared worker state, publication intent or remote
repository.

## What the 715 retained parent records require

| Work | Count | Result |
|---|---:|---|
| Component-cut parents | 503 | Finite boundary/blocker/catalog checks passed |
| References to local SAT leaves | 212 | Deduplicated to 190 exact local formulas |
| Distinct local SAT leaves | 190 | All have retained, independently checked actual certificates |
| Resolution-lifting chains | 99 | All 846 recorded resolution steps and collision cells checked |
| Referenced master collision clauses | 450 | All found in the unchanged 75,228-clause master prefix |
| Transitive source parents | 99 | 91 were outside the retained 715 records |
| Retained strengthening clauses | 2,049 | All 2,052 recorded D4 literal images match their parents |

The parent namespace matters. Saved and strengthened source IDs refer to
stage 2; live resolution-lifting source IDs refer to stage 3. Strengthened
leaves use the saved shortened core, rather than silently substituting the
original larger core. `prepare_audit.py` checks those dependencies explicitly.

The 190 leaves are distributed as NW 56, NE 50, SW 51 and SE 33. Each entry in
`leaves.json` records its exact base-CNF hash, signed assumptions in their
serialized order, assumed-CNF size and hash, and every retained parent that
uses it. The semantic deduplication key includes the quadrant CNF hash and
the normalized signed assumption set.

## Exact local formulas

Each local base has 13,104 variables and 55,257 clauses. They were recovered
from the frozen full C3333 CNF by inverse renaming every private variable,
preserving literal signs, duplicate occurrences and clause order. Every
recovered local hash matches its historical hash.

| Quadrant | Original full-CNF clause interval, 1-based | SHA-256 |
|---|---|---|
| NW | 75229–130485 | `f244c844477df73bad7d534519c6e992aedb6ef6e81b0c45e8b008f5f215c240` |
| NE | 130486–185742 | `2a7cebdbf2fae3693c7c760b21a070c287e6832af0344e074accd170ff83bafe` |
| SW | 185743–240999 | `79d0af1e0561dbd5e36cd4ec72a76cd9c93c28faabbafde172596f5dff75203c` |
| SE | 241000–296256 | `a301d13c33caeb4134be96a8f1c5a6ab026469fca0c801845914478de957c0de` |

The actual local bases are included under `quadrants/`. The unchanged master
prefix is also included as `quadrants/master.cnf`, with SHA-256
`b50f38082f5d860178be57e80ed28a19b2fdca3720ef8cace679b04afe2e56de`,
also recorded in `quadrants/manifest.json`.

For a leaf with assumptions `a₁,…,aₖ`, the checked formula is the local base
followed by the input unit clauses `[a₁],…,[aₖ]`. No additional solver
assumptions, saved learned clauses or other retained cuts are inserted. UNSAT
of that exact formula establishes the corresponding clause
`[-a₁,…,-aₖ]` conditional on the local base.

## Certificate handling and resource bounds

The executed runner is `run_batch.py`, SHA-256
`8e80015c086fc6c2e7ad6ff84512af40a294aed686dd05e3e8b90ac104a39d64`.
`replay/plan.json` records the approved limits: 900 seconds total, one solver
at a time, 15-second solver work budget with a 20-second wall limit, 16 MiB
per proof file, 20 seconds for each checker phase, a 512 MiB free-space
reserve, and a 128 MiB retained-payload stop threshold. No limit was reached.

For each successful leaf, the runner:

1. Reconstructs and hashes the exact assumed CNF.
2. Starts a fresh proof-logging solver, or reuses the one exact pre-existing
   unit certificate identified in `leaves.json`.
3. Requires `drat-trim` exit zero and `s VERIFIED` on the actual raw trace,
   while obtaining a trimmed binary proof and used-input core.
4. Requires a second `drat-trim` acceptance of the trimmed proof against the
   same exact assumed CNF.
5. Compresses the actual trimmed proof and input core, verifies their
   decompressed bytes, saves all hashes and receipts, then removes only its
   now-redundant raw and temporary intermediates.

All 190 reported trimmed cores use zero RAT lemmas. The batch retained 145,323
core lemmas in total, with 10,164,736 reported resolution steps. The compressed
proofs occupy 4,973,080 bytes and compressed used-input cores occupy 2,097,066
bytes. Per-leaf receipts and logs bring the retained replay directory to
8,877,632 bytes. The largest decoded proof is 1,154,636 bytes, below its cap.

`retention-audit.json` independently checks all 380 compressed artifacts,
reconstructs all exact assumed-input hashes, checks every receipt/log hash,
and confirms each used input clause belongs to the corresponding original
local CNF or listed unit premises, allowing only duplicate-literal removal
and literal reordering. No additional solver runs were made for this audit.

## Recheck without the original workspace

The exact four bases, assumption lists, actual compressed proofs, checker
source and verification helper are included. No SAT solver installation or
network connection is needed to recheck the retained certificates.

```sh
python verify_retained.py
gcc checker/drat-trim.c -D_DEFAULT_SOURCE -std=c99 -O2 -o drat-trim
python verify_retained.py --checker ./drat-trim
```

The first command checks artifact integrity, input reconstruction and the
recorded gates. The optional checker command replays all actual retained
proofs with `-U`, requiring positive RUP. The source is unmodified
`marijnheule/drat-trim` revision
`2e3b2dc0ecf938addbd779d42877b6ed69d9a985`, source SHA-256
`d834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee`.

`prepare_audit.py` reproduces the finite/dependency preparation from the
recorded original workspace layout. Its inputs are pinned in
`source-manifest.json`; extracted component certificates, retained parents,
retained cut images, transitive parent records and catalog data are also
included for inspection. The full original research checkout is not required
for the independent certificate recheck described above.

## Finite geometric checks and their limits

Every retained component has at most four cells: 317 have one cell, 151 have
two, 30 have three and five have four. The audit verifies the complete
four-neighbor boundary, recorded tile/cross-hole blockers, selected pattern
data and each required catalog alternative. For this retained family, the
small-component argument can be phrased without signed-stripe arithmetic:
a connected five-cell V tile cannot fit inside a closed component with fewer
than five cells. The catalog must therefore supply holes at those cells.
The finite records have been checked; the general theorem and its connection
to the official packing definition still need Lean proofs.

All 99 resolution chains use actual binary non-overlap clauses from the
unchanged master, and their recorded collision cells lie in both independently
enumerated V footprints. The chains remain conditional on their starting
clauses, for which the 190 local certificates now supply external evidence.
The D4 checks verify literal images by physical footprints, cross-hole cells
and catalog hole sets. They do not assume that arbitrary counter/selector
auxiliaries form a syntactic CNF automorphism.

## Runner review and preserved history

A separate agent reviewed the executed runner's exact-input, fresh-solver,
checker and retention gates. It identified one fail-closed reporting edge:
a phase begun after the total deadline could return before creating logs,
and the old `accepted()` helper would then raise while opening a missing log.
That edge did not occur in the completed 96.513-second run and cannot create
false acceptance.

The executed source remains unchanged. `run_batch_guarded.py` is a separately
named future version that checks phase status and log existence first, and
reports resumed cached receipts separately from newly started solvers.
`runner-postrun-fix.patch`, `runner-review.json` and five small controls
document those changes. No new solver run or checker alteration was made for
the fix.

The upstream general `lrat-check` failure discovered earlier is not involved
in this batch: both acceptance gates here use unmodified `drat-trim`.
External CNF refutations and finite audits remain distinct from Lean kernel
checking and official acceptance of the full target.
