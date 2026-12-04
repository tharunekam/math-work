# Pattern normalization V2: reduce repeated finite-set computation

**Status: source repair prepared; V2 has not run in Lean.** All 24 theorem statements, all definitions, the 658 catalog rows, the exact transpose table, the 329 representative indices, and the saved positive flag list are unchanged. Only three proof bodies changed. Fourteen ordinary `#check` commands provide bounded, best-effort progress diagnostics; they add no theorem or axiom reports.

## Actual failure being addressed

Hosted bridge run `47259166210`, at evidence commit `a0eadd18db344d0110803487e46ef3136025d29e`, tried the original source SHA256 `77beb8a805c47507feca3406d9f44eb4b410ca3bedf0403fb9218cad710652ae`. The process exited **-9 after 862.556041713 seconds**, with its configured timeout still 900 seconds, `stopped_for: null`, no compiler-error entries, and zero-byte stdout and stderr files. The recovered receipt is 52,274 bytes, SHA256 `5236ce8a615969b250b2f9b3d5ceae00e07fcb3c67e632855076267fa8ca01d2`.

These observations do not establish whether the cause was memory exhaustion, an external kill, or another condition. They also do not identify the last completed declaration. The new progress commands are intended to improve that evidence in the next real run. They are never acceptance evidence.

## Three proof changes

`representatives_card` proves the unchanged literal list is the image of `List.finRange 329` under `j ↦ 2*j`. The map is injective by natural-number arithmetic. The finite-set cardinality then follows from `Finset.card_image_of_injective`, without reducing the concrete list's duplicate-removal computation. The exact list identity still uses ordinary kernel-checked `decide`.

`representatives_lower` uses the same list identity locally, converts list membership into an existential even-index witness, and proves this is equivalent to parity. Its remaining finite decision checks only the numerical relation between parity and the saved transpose-index table. It no longer decides membership in a freshly normalized 329-element finite set for each of the 658 catalog indices. The two proofs each retain one local enumeration identity so the global definition and theorem inventories remain unchanged.

`normalizeIndex_mem` uses a general argument. If the index is already selected, it is unchanged. Otherwise, `representatives_lower` and the absence of a fixed transpose index imply that its transpose is strictly smaller. Involution makes that transpose a representative. This proof performs no 658-case closed finite decision.

The source still has ordinary finite checks for the other catalog facts. Their actual elapsed time is unmeasured here. The reduction removes specific repeated computations visible in the source; this packet does not claim a measured speedup or guaranteed completion within 900 seconds. It makes no runtime-limit or acceptance-policy changes.

## Provenance and review

The `reference/` directory preserves the original source, its manifest and independent table-audit record, the genuine failed-run receipt/readback and empty compiler outputs, and the exact physical dependency source that compiled successfully in that run. The prior table audit is retained as historical evidence; this repair checks byte-identical data rather than rerunning the original generator or solver-related audit.

One authorized read-only GitHub connector lookup of the pinned Mathlib source confirmed the exact `Finset.card_image_of_injective` API at revision `0df444a360eaa60ab8c11dca51a86af692955474`. The exact decoded source is preserved as `reference/Mathlib-Data-Finset-Card.lean`. No canonical OMA repository was read and no remote mutation occurred. The other APIs already occur in sources accepted by the actual V3 run.

The local static verifier checks all 24 headers and axiom-report requests, unchanged definitions and literal arrays, the exact three-body change set, the fourteen diagnostic names, proof-bypass-token absence, genuine failure binding, reference hashes and packet integrity. It does not execute Lean. Run its read-only frozen check with:

```sh
python3 -B c3333-pattern-normalization-review-v2/verify_static.py --check-manifest
```

The physical theorem retains its original legal-packing, C3333 budget and exact NW catalog-membership premises. No hypothesis is weakened. There is no new axiom, unchecked computation, proof placeholder, catalog-completeness claim, auxiliary-variable extension result, official target acceptance, or publication claim. Earlier frozen sources, hosted packets, leases, STATE and CONTROL files remain unchanged.
