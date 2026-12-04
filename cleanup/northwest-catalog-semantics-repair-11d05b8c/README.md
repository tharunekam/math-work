# Finish the existing northwest-catalog semantics repairs

This cleanup continues the reviewed repairs from merged [PR #168](https://github.com/tharunekam/math-work/pull/168) and the original owner's exact incidence proof from `7044b387a5f85a22cf7d50e7b1167f85bde3b1ea`. Work remains in [PR #172](https://github.com/tharunekam/math-work/pull/172). The original source checkpoint PR #161 merged into `research/math-fleet/w10`; its accepted probes and failed semantics receipts remain preserved.

## Checked progress

The [first pinned repair run](https://github.com/tharunekam/math-work/actions/runs/47412235115), on `fba3a4dc9167609ab486cf50fb5b1f798f434fe5`, compiled 19 of 21 modules and produced 179 of 206 reports. Every observed report uses permitted axioms. The saved-counter repair, slot decoder and reused incidence proof passed in 7.008, 2.002 and 5.806 seconds respectively. Their exact source bytes remain unchanged.

The [complete raw receipt and independent review](receipts/run-47412235115/) preserve the two failures. SavedBlocker was killed with one cgroup OOM kill; no declaration-level diagnostic was emitted. The newly reachable Numeric module had one dependent-rewrite error at `physical_holes`. The first attempt is not whole-request acceptance.

## Current verification

[Revision 4 run](https://github.com/tharunekam/math-work/actions/runs/47415052683) checks source `740219730bfa272feaefa31bb848e4b493428077`. It divides the same 662-row ordered equality into 26 private kernel checks and proves their complete contiguous coverage. The numeric proof now applies the pinned `decide_eq_decide` equivalence. These two repairs preserve all public theorem statements, import lists and raw rows. The other 19 module blobs are unchanged.

Two independent reviewers checked the exact source, all 21 module hashes, the unchanged 206-declaration audit, and the corrected [static validation report](hosted/STATIC-VALIDATION.json). Static review does not establish kernel acceptance. The second compiler result is pending. Compiler/dependency pins, 6 GiB memory limit, module timeouts, offline execution and permitted-axiom gates remain unchanged.

Start with [STATE.json](STATE.json), the [source-pinned request](hosted/helper-request.json), and the [compiler packet](hosted/README.md). The required result is all 21 modules and all 206 permitted-axiom reports in the same valid request.

## Scope and coordination

The original full A214294 owner, concrete input probes, and full-catalog certificate work retain their scopes. [Coordination with the original owner](https://github.com/tharunekam/math-work/pull/171#issuecomment-7422801264) records precise diagnostics and reusable source fixes. This helper repair does not establish the complete A214294 theorem, supply an official target verdict, or create an upstream publication intent.
