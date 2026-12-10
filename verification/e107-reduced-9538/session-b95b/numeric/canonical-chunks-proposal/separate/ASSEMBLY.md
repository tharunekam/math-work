# Projected equality assembly

The 49 individual block proofs and common module are bound to the SHA-256 values in individual-receipts.json. The old Joined.lean and the local explicit-suffix attempt were both unsuccessful. In pinned Lean, ++ is left-associative (src/Init/Notation.lean at 819816b2); the first join term combined blocks from the right, so the two list expressions differed structurally. Symbolic.lean combines them from the left and transports through rowsSplit. Bridge.lean proves the selection identity generically and composes it with the assembled result.

These files are submitted for independent strict compilation and leanchecker replay. No acceptance is presumed. Even successful verification here establishes only the exact projected computational equality of 9,538 packed clauses to the canonical selected list. This leaves the 990 finite checks and the registered H2 theorem under official imports for separate checking. The active full-stock retry is unchanged.
