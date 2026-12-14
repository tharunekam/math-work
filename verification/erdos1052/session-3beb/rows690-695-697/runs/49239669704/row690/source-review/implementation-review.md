# Independent review of the next E1052 row verifier

Reviewer: `/root/audit_prs`, session `sess-20261214-0600-3beb`.

The static review passed. This authorizes interpreting the ensuing native run; it is not a Lean verdict and proves neither the whole H3 obligation nor the Erdős 1052 root.

## Exact inputs

- Frozen proof-source commit: `3facff8f70077d3a5ac541b9c8a365f66420e609`.
- Verifier: 31,988 bytes, SHA-256 `c5af7cdaa9dff970ccf0726199d2fc2e5bccd4d4334030ce33fa8c8c53a18330`.
- Construction audit: SHA-256 `7b0cd112041d83f7406dc10a59d866a2b66af54cc03c4c9e8e93688e88b2b23e`.
- Previously accepted verifier baseline: SHA-256 `121c9281536142c976b8a83e88fb2d5f170d77fbccbf276a4c07e0f5279bed15`.

The companion JSON records 95 source bindings. Each SHA-256 and byte count was computed from the inspected bytes, and each Git blob SHA-1 was independently matched to the exact frozen commit's native Git tree. Original row files absent from the sparse local checkout were inspected through the already preserved original-byte copies; their static SHA-256 and Git blob pins matched the canonical paths in that frozen tree. An attempted lazy native blob fetch encountered a storage error before this fallback. No proof source, checker, or hosted execution was changed in response.

## Gate construction

The new command-line audit digest is carried from the finalized request into the verifier. The request is authenticated against its immutable controls commit, and the verifier bytes are checked against its request digest. The verifier binds the construction audit before using its variable segment count. Independent static constants separately pin each original base, table index, source SHA-256, and Git blob SHA-1. A substituted audit cannot silently change those identities.

The audit requires exactly the three claimed rows, all three true signature-review flags, a contiguous and unique segment set, the corresponding Data/Initial/Assembly modules, and a fully hash-bound explicit guard. The original position, acceptance, and unconditional semantic closure signatures match the inspected assembly sources. Literal root-qualified guard applications disable both automatic-implicit modes and apply the three original theorem constants with `@`, including the exact certificate, index, base, mode, and exponent 53.

| Row | Segments | Project modules | Compiles | Replays | Actual stages | Bound inputs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 690 | 24 | 30 | 31 | 31 | 63 | 33 |
| 695 | 24 | 30 | 31 | 31 | 63 | 33 |
| 697 | 25 | 31 | 32 | 32 | 65 | 34 |

The first replay is fresh PureNumericDefault, covering its full 32-import Init closure from an empty environment. Every other bound project module is reached from Assembly and replayed after its dependencies. The explicit contract module is separately compiled and replayed. Exact final object, source, and stage counts exclude incomplete partitions.

Eighteen critical hashing, import parsing, object sealing, watchdog, compilation, replay, snapshot, and text-export functions/methods are AST-identical to the accepted baseline. Every generated object is sealed before later imports, the whole object set is checked repeatedly, unexpected sidecars are rejected, all source snapshots are bound before and after execution, and the executing verifier plus SDK inventory are checked before/after. Each proof command remains limited to 300 seconds, 3500 MiB process-tree RSS, and one thread. There are no proof-stage retries.

Failure or cancellation preserves actual command receipts, diagnostic streams, a failure status, and a nonzero process exit. The axiom parser requires the exact three named reports, strips only terminal universe suffixes, and admits only `propext`, `Classical.choice`, and `Quot.sound`. The inspected failure path cannot return PASS after a rejected or interrupted stage.

The review also exercised eleven concrete malformed audit records: missing/duplicate rows, a changed original base/index/hash, a missing canonical signature, Boolean segment count, mismatched cursor count, missing or duplicate segment path, and a foreign guard path. All were rejected. These checks exercised Python metadata validation only; no Lean process was invoked.

## Remaining evidence boundary

Acceptance requires the actual pinned hosted job to finish every native gate. Its final report, ordered stage events, receipts/reservations, source and object inventories, exact contract output, and artifacts must then be independently reconciled. Static review, source generation, prior row success, and a workflow setup success are not substitutes for that evidence.
