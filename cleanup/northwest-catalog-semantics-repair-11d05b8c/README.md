# Finish the existing northwest-catalog semantics repairs

This bounded cleanup task checks the exact counter, decoder and blocker candidates delivered by merged PR #168, while reusing the original owner's latest incidence proof from commit 7044b387a5f85a22cf7d50e7b1167f85bde3b1ea. The original source checkpoint PR #161 merged into `research/math-fleet/w10`; its accepted probes and failed semantics receipts remain preserved. The separate full A214294 owner, concrete input probes, and full-catalog certificate work retain their scopes.

Start with [STATE.json](STATE.json), the [source-pinned request](hosted/helper-request.json), and the [compiler packet](hosted/README.md). Kernel compilation is pending at this preparation checkpoint. The required result is all 21 modules and all 206 permitted-axiom reports under the existing pins.
