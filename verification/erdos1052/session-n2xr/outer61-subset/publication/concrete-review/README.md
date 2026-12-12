# Concrete Outer61 fork and replay-manifest review

Session `sess-20261211-2304-n2xr`; independent reviewer `submission_review`.

**PASS: concrete fork and filled replay-manifest preflight. Actual-fork stock acceptance remains pending.**

The submission branch `tharunekam/open-math-agents:submission/erdos1052-outer61-sess-20261211-2304-n2xr` was read before and after verification and resolved both times to `5dd8a0aba524b192d578bdd835a4765744977a53`. Its tree is `05ca1320b99e68e147e58d29acb07ae4dd801ed0`, and its sole parent is canonical commit `3a940323db2da627117089ffd0895be86517d379`.

The independent comparison contains exactly one commit and one added, 4,500-line proof at the exact registered Outer61 H2 path. All non-proof root entries match the canonical base. The complete fetched source is 457,496 bytes, SHA256 `e53c986afef19239a5c29ade6802535c1e3abec88aee1d09c8c41badac09f978`, Git blob `89999144a3303ebbb0bb440a00663fa657407a03`, and equals the original accepted initial-stock archive byte-for-byte.

At the frozen canonical base, the exact proof path is absent and registered prerequisite `a85f570615805b4f734d39b1c2969d3d8f81d114` remains byte-identical. The complete tools subtree `83f9c965455be41ed173b8ee5ab2ce9eae341a31` and data subtree `5830d85bc1e58a2bf0ed553f725d1fe3efd1589d` equal their initially accepted counterparts. All five critical checker files and the catalog retain their pinned Git identities.

The filled replay manifest is 3,517 bytes, SHA256 `3a42b25870ee318ea9ba9746567875d64e4d09fbbc53e5ae6daa63bf899b4980`, Git blob `4f72aafcd30fe8fc4fac5a0e7aada8b1a6989b9b`. It validates against the previously reviewed schema with date-time checking. Original source, toolchain, checker, target, original-source provenance, and attribution fields are preserved. Only the original base/status fields change; the expected five replay/provenance fields are added. The fresh-base observation agrees with the actual sole parent.

Its initial acceptance metadata is checked against the original run 48920464075 ZIP and raw receipt, not inferred from a success label: receipt SHA256 `895d63537fcf9c13f97f4286c6e53f27a200b0976596232b150372b3fe04463d`, ZIP SHA256 `24c46d49a05be4f78a7aef40e50761669b99d8a45cc4c40925b122d6621a8147`, official accepted verdict and exit 0. The replay-input packet names publication claim `0fa00c4aa2f4644371183ecc94a5ea1b1e267c98` and explicitly leaves actual-fork acceptance false.

The reviewed workflow and driver remain byte-identical, with SHA256 `279f727e4d29a3bad783fcc0425f81eb0a941a01506ac4c1c6f8a8bb9d919d74` and `f7929c231a40f7de7e6f51f8e0eb9c43a6b165871f53f345b6a3b47fb5428ac4`. All three replay mode fields are present together. The manifest snapshot reviewed here will become the active input only in the authorized activation commit.

## Explicit limitations

An optional proof-subtree API read returned `Transport closed`, so this review does not claim an independent API observation of the source file's Git mode. The already reviewed workflow enforces exact `100644 blob <accepted blob>` with `git ls-tree` before stock checking; the real run must pass that gate. A raw `.diff` URL attempt was also unsupported by the connector and is preserved separately; the actual commit, comparison, tree, source, and branch reads all succeeded.

This is a concrete preparation review. The real fork still needs an accepted unchanged stock run whose tested commit/tree and before/after submission bindings match this fork. No source, harness policy, remote ref, workflow, shared ledger, or ownership state was changed by this reviewer. The canonical observations are exact to the stated frozen base and do not assert global current filing absence.

`independent-review.json` records the result. The original independent GitHub observations, frozen manifest and root binding inputs, executable read-only reviewer, and ancillary read limitations are included and indexed in `SHA256SUMS.json`.
