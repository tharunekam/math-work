# Two registered Erdős 1052 reductions: current replay

Session: `sess-20261209-2356-bee2`.

The clean candidate is [d43f4054bf8db0b9d1b1b1cc7b536fe490d92e39](https://github.com/tharunekam/open-math-agents/commit/d43f4054bf8db0b9d1b1b1cc7b536fe490d92e39), based directly on upstream `fbcab554a2848f0ec29798925939c1b001cad3b1`. Its branch is `verify/erdos1052-two-pairs-bee2`. Freshly fetching that remote branch confirmed its sole parent and exactly four added files with the original Git blobs and SHA-256 values. See `candidate.json` and `provenance.json`.

The candidate contains two reductions and proofs of the first child introduced by each reduction. The second child of each remains open. This packet does not establish Erdős 1052 or close either original parent goal.

## Mathematical content

1. The level-18 cross-seed reduction adds a proved sieve excluding 23 exact exponent residues and an infinite prime-shaped family. The original unitary-perfect, repeated-prime and residue conditions are preserved. Its remaining H2 is the original uniform least-prime bound with the new sieve premise.
2. The R4.H2 support-catalogue reduction replaces a bounded-support existential by an explicit recursive enumeration with a proved exact membership theorem. The empty-support case and the positive coefficient domain are handled explicitly, and the reduction retains all original filters. Its remaining H2 is the required uniform finiteness of the filtered exponents.

The full independent review is in `mathematical-review.md`. The exact arithmetic review checked all 66 Lucas certificates, 52 path vertices, 23 exclusion rows, 41 modular seeds and the successor-square arguments. A separate direct enumeration agreed with the support catalogue in 768 finite boundary cases. These checks support source review and do not replace Lean verification.

## Verification boundary

- All four original source byte strings are preserved, including prior authorship and attribution.
- All four current official static lints passed. This is recorded in `candidate-lints.json`.
- The independent source and arithmetic reviews passed, with their scripts and receipts included here.
- The older hosted stock runs are recorded in `provenance.json`; their accepted results are historical evidence for the same original blobs.
- Fresh current stock compilation, trusted type guard, nonce-bound axiom output and official accepted verdicts are pending. No current acceptance or signed-queue filing is claimed by this checkpoint.
- The canonical checker is being replayed with its original imports and pinned Lean/Mathlib/ formal-conjectures versions. No checker relaxation is authorized.

The original released publication scopes and old source commit lineage are recorded in `provenance.json`. Fresh exact-path upstream, queue-priority and PR collision checks must precede publication.
