# Erdős 107 finite coloring proof

The exact target is `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1`. It concerns triples on 16 points, under a packet condition and four fixed colors. The proof obtains the disjunction of four specified configurations.

## Completed modular theorem

Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` accepted `W40Complete.solution : W40Exact.H1` with zero placeholders. The sole dependencies in the axiom audit are `propext`, `Classical.choice` and `Quot.sound`. The definition of H1 is copied literally from the canonical reduction at Git blob `bbf68921225f11cb14b6ef57171b2ef4841fdd2f`. The root accepts only the coloring hypotheses of that statement. Its terms and full checker receipt are in `hosted/exact-statement/`.

All 150 geometric implications follow from their original path conditions. Their 149 exhaustive Boolean splits cover every coloring. An independent set of 150 kernel checks replays the original propositional refutations. All 24 SHA-256 authenticated shard artifacts, each source hash, module hash and checker result have been cross-checked. The per-leaf receipts are in `hosted/checker-receipts.tar.xz` and listed in `hosted/verified-index.json`. All sources can be regenerated from the branch archives and scripts as the two pinned workflows demonstrate.

[Complete geometric theorem](https://github.com/tharunekam/math-work/actions/runs/47439512078) · [Independent raw certificate verification](https://github.com/tharunekam/math-work/actions/runs/47438239299)

## Single-file upstream submission

The upstream proof must import the canonical reduction and fit the 524,288-byte limit. The exact 236,750-byte candidate is in `packed/` with the generator, SHA-256, successful official lint result and independent kernel check of the entire geometric argument conditional on four concrete, closed Boolean computations. It contains zero placeholders. Keep status IN_PROGRESS until the actual candidate obtains a successful official checker verdict.

Four signed DPLL trees in `pruned/` contain 56,729 decisions and 56,733 leaves in total. The embedded hexadecimal numeral source is 193,372 bytes. Each of the four externally checked trees independently refutes the matching original 35,750-clause CNF. Running parallel propagation on these pruned trees closed every row in 19–20 passes. The corresponding Lean procedure has a kernel-verified soundness proof. A nine-row, 161-clause original core passed the complete packed kernel computation, the scalar proof and the prepared watched-literal kernel check. See `packed/`, `staged/`, `pruned-watched/` and `parallel/` for the source and distinct scopes of the receipts.

Continue canonical-import verification, official single-file checking and compact replay optimization. Use the latest pushed evidence and inspect active runs before repeating a computation. A publication requires the exact accepted single-file proof, upstream base, command, output, exit code, and axiom audit. Recheck open PRs and queue receipts before filing.
