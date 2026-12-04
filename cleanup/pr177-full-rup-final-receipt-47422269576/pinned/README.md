# Complete catalog refutation by individual steps

This packet checks every one of the 19,836 positive additions in the exact original catalog certificate. It uses the individually checked-step construction that actually passed in run 47417252507. It makes no pre-execution claim that the complete catalog, physical packing interpretation, or official A214294 target has been accepted.

## Measured construction

The accepted longest individual step used 1,186 hints, 3.807785092 seconds, and peak RSS 2,074,996 KiB. The largest 32-step block, with 9,425 hints, passed as 32 individual declarations plus symbolic composition in 19.639790536 seconds with peak RSS 1,893,396 KiB. The independent 46-report audit passed. The exact accepted receipt is included as a pinned calibration reference.

Combined 32-step and 256-step reductions previously exceeded memory controls. This packet never performs a combined reduction across multiple positive additions. Every leaf theorem performs exactly one kernel reduction. Group and final proofs use balanced applications of the accepted scan_append theorem.

## Complete proof and audit inventory

The generator reproduces the original 56,519-clause CNF, all 19,836 positive additions and all 1,183,030 hints from the hash-pinned archive. Data sources are byte-identical to the previously accepted RUP probe sources.

There are 78 consecutive groups of at most 256 additions. Each group module declares every individual one-step theorem and one balanced summary theorem. A final module composes all 78 summaries and applies the accepted RUP soundness theorem, with the actual last empty clause.

The exact unique declaration count is 19,927:

* 19,836 fresh individual-step theorems;
* 78 fresh group-summary theorems;
* one fresh final refutation theorem;
* 12 inherited declarations from eight reused_verified modules.

Each of the 78 groups receives its own fresh independent audit of every declaration in that group. These group audits contain 19,914 distinct reports in total. The final fresh audit contains 91 reports: the 12 inherited declarations, all 78 group summaries, and the root theorem. The repeated summaries are explicit: there are 20,005 raw reports across audit scopes and 19,927 unique declared names. No leaf declaration is dropped from its independent audit.

## Receipts and coverage

Every group receipt contains its complete required name list, actual axiom map, missing/duplicate/unexpected names, source and object identities, and hashes of the exact compiler/audit records. Each group receipt is bounded by 512 KiB.

The final console receipt remains bounded by the existing 512 KiB limit. It binds all complete group receipts, the complete compiler ledger, required-declarations.txt, and audit-coverage.json by exact byte lengths and SHA256 hashes. The full named inventory and missing-name list remain in the artifact; they are not truncated. The final receipt cannot pass unless all 78 group audits pass, all 19,927 unique names are covered, all 78 expected repeated summary reports are accounted for, and the final root/audit pass.

The compiled objects and every raw source, compiler log, audit log, record, and named receipt are preserved. The expanded artifact cap remains 512,000,000 bytes. The member cap is explicitly 1,200 because this request contains 87 proof-source modules, 79 independent audit modules, 166 compiled/reused objects and compiler records, and 78 named shard receipts.

## Bounded execution

Compilation remains offline, with stock pinned Lean 4.33.1 and Mathlib, a 6 GiB container memory ceiling, two CPU quota, and at most two Lean processes. Each process uses -j1. A watchdog terminates a process above measured RSS 2,600,000 KiB.

The heaviest 256-step group (CatalogAtomicGroup064, 35,674 hints) runs first, with a 180-second compilation cap and a 15-second complete independent audit cap. It must pass both checks, and both measured RSS peaks must be at most 2,200,000 KiB. This directly checks the larger module before the remaining groups start.

The remaining 77 groups are scheduled by descending hint count on two workers. Each compile cap is max(10, ceil(3 + 1.35 * measured_pilot_compile_seconds * group_hints / 35674)), with a hard limit of 180 seconds. Every group audit has its own 15-second cap. The conservative two-worker cap bound, including all group audits, must fit the remaining group phase with 30 seconds of scheduler margin. Otherwise the full scan is skipped and the receipt fails closed.

The entire compiler phase is capped at 3,000 seconds with 120 seconds reserved for final assembly and 120 seconds for the final audit. Each completed group and audit records durable progress immediately. Source download, setup, generation and compilation also share an absolute 3,900-second execution deadline. A timeout, watchdog stop, missing report, invalid axiom, missing object, changed input, or uncovered declaration prevents acceptance.

## Reuse and scope

Only the same eight source/object pairs from accepted run 47405204675 are reused. The exact prior 75-file artifact manifest, raw receipt, object hashes, logs and runtime pins are checked before reuse. Reused modules have no fresh exit-code or elapsed-time claim. All 79 new proof modules and all 79 independent audit modules are freshly compiled.

On success, the proved proposition is Packing35.CatalogRupCore.Impossible Packing35.CatalogRupReview.catalogDB 56519. Physical input semantics and the official target proof remain separate obligations. official_checked, full_root_accepted, and publication_ready remain false. This packet does not publish, merge, release a target lease, or create publisher-ready.json.

## Launch

The owned verification-branch workflow is .github/workflows/c3333-catalog-full-atomic.yml. Its only trigger paths are this packet and that workflow. All generated sources are reconstructed on the host from pinned bytes before compilation. The complete request, deterministic generator, runtime checks, source hashes, audit inventories, resource gates and checker receipts are reviewable before any downstream acceptance.
