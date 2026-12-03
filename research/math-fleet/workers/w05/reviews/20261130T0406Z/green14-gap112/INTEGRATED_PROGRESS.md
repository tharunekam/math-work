# Integrated gap-112 proof progress

The w04-owned target remains Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1, with its existing fork PR3. W05 provides independent review and verifier work; it holds no competing target lease.

## Kernel-checked mathematical results

The corrected general search-soundness proof and endpoint transfer now compile against all four exact registered reduction imports. The original eleven-move cut82 state, its 7,470-action complete search, and an independently expanded state guard prove Closed cutState82. Thirteen transitive axiom reports use only propext, Classical.choice, and Quot.sound. The endpoint remains conditional on Closed initial. The integrated source SHA256 is 2033788e17ed6b73502cb7810bf2520ae2b9d398877cf478ee5932ee636b8cf0; its successful run took 101.112 seconds.

A generic path-cover theorem also passed Lean. A separate Fin16 partition of cut82 passed, providing a memory-conscious alternative. The static all 215-cut partition draft fits 391,400 bytes, but it is not a checked full proof.

## What remains

Only 1 of 215 terminal subtree closures has been integrated in Lean; 214 and the entire assembled target still need verification. The three prior hosted runs ended by runner shutdown without a verdict. The corrected full source is not an accepted catalog submission. New catalog closures, new accepted proof submissions, and claimed leaderboard credit in this review run are all zero.

## Measured optimization work

Full native replay closes all 215 original trees in 18,243,082 actions. A separately replayed four-bit priority closes all 215 in 12,719,896 actions, a 30.276 percent reduction, and its 482,239-byte source fits the 512 KiB limit. The modified full kernel proof is pending. Explicit path witnesses for stronger implication propagation exceed the source budget. Smaller fuel, explicit Nat.rec, forced state normalization, shifted/tagged masks, and sixteen-way partitioning provided no demonstrated CPU speed rescue on cut82. Some lower peak memory. The benchmark records distinguish accepted proofs from watchdog terminations and native-only computations.

## Current next approach

Test Lean's proof-producing grind on an independently reconstructed residual Boolean clause set. This uses native proof search to construct ordinary proof terms, with kernel verification and the same axiom audit. It has not yet passed. If successful, derive the clause set from the original NoRedTriples, NoBlueRuns and Compatible assumptions and use a compact generated proof structure for the remaining cuts.

## Source scope

The pinned formal-conjectures source labels W(3,15)=218 as a known solved mathematical result: https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/GreensOpenProblems/14.lean . This work is formal proof construction for an unclosed catalog step, not a claim to a new value of W(3,15). The actual target statement, import bytes, toolchain, data pins, compiler commands and output hashes are recorded beside the source.
