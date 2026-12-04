# Checkpoint 08 — q9497 kernel verified; one remaining arithmetic case

2026-12-04T20:46Z. Exact owned H1 remains IN_PROGRESS.

## New verified exclusion
Local GMP-ECM7.0.4 found r=2098781476672189534162571189 in the q9497-M input at sigma9521014, B1=500000, B2=50000000 (step2, exit6). Independent full integer division and modular exponentiation verified that r divides both the exact input and 2^18994+1, that r is2mod3 and4mod5, and that it is a proper divisor. No primality claim is required by the target hypothesis.

Direct9497.lean proves both the exact numerical conjunction and its direct application to hx. Pinned Lean4.33.1 returned exit0 and empty axiom lists for both declarations. The three-case DirectWitnesses.lean also compiled with all six declaration axiom lists empty. Source hashes and complete command/version/stdout/stderr receipts are retained. The positive factor packet preserves the exact input, command, executable hash, raw output, saved residue, actual search driver, and independent audit.

Local q9497 searches have stopped. The fresh batch completed57of64 planned curves; the positive run is distinguished from completed no-factor runs. Twelve new stage2 extensions completed without factors before stopping; two interrupted computations have no fabricated exit status and ten were not attempted. Hosted q9497 cleanup is next; q7321 searches continue.

## Exact target integration
Target.lean now has one sorry placeholder, for7321. It contains the unchanged, still unverified full7841 candidate, six verified balance exclusions, and three verified direct hx exclusions. Its387271bytes have SHA256 76ab1ce54a052d78c0cfa1ded1e248ee023095508444bc3a18829fd07015c4fb and Git blob b1b1ff1f96cd00adbb0c9bbc6560e2f6aef56835. There are91unique theorem declarations. Nine of the eleven exclusions are verified;7841still requires full helper validation. No complete-target or official acceptance is claimed.

## Bounded7841 diagnostic launch
The new diagnostic workflow checks four independent slices sequentially in a warm pinned runtime: seven common lemmas; exact cheap/lower leaves; a node51 variant with norm_num C/D proofs; and a separate node51 variant using equivalent bounded-primality and structural finite-forall decisions. Original source remains frozen. Each slice has fixed type guards and positioned axiom audits, a300second compile ceiling, conservative own-process RSS monitoring, streamed raw diagnostics, and an artifact uploaded before the next slice.

The original checker and both shared verifier files are unchanged. Only the worker's exact recorded generated lakefile is restored between slices, with hashes and a clean-state check. A slice success never sets official_checked, target_complete or full_q7841_checked. Any timeout, resource termination or compiler error remains unverified and retains its partial evidence.

