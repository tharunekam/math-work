# Source-bound numerical diagnostics

Session `sess-20261210-0027-b95b`. The original 413,309-byte split-42 source is bound by SHA-256 `26ecbd332c473bb4bc3ac52147a44ca009ea9d33ae599e022a9a804675afb3cb`. All 990 words, all unit clauses, reconstruction choices, and selected mask are retained.

`prepare_projection.mjs` extracts numerical computations into standalone `Init` modules for profiling. It regenerates the 9,538 selected rows with the archived independent `encode16` generator. These projections do not establish the registered theorem or replace official checking. `pack_raw.mjs` encodes all 9,538 rows in 38-bit words; the JavaScript round trip and compiled Lean comparison verify exact data, but only a Lean kernel proof against the original canonical generator can authorize the read-on-demand semantic base.

The first persistent-array projection compiled and evaluated cases 0 through 11 successfully. Its kernel probes did not complete successfully: Lean reported a stuck decision instance. The pinned tactic masks some kernel exceptions behind that message, so it does not by itself establish noncomputability. Do not treat those failed probes or their automatically generated `sorryAx` diagnostics as proofs.

The later lazy reader projection avoids constructing the entire clause database per case. Exact kernel results, limits, source hashes, and separate `leanchecker` outputs are retained beside each projection. Component success and individual numerical cases are distinct from all-990 coverage, the one-time canonical packed-row equality, and a full accepted upstream verdict.
