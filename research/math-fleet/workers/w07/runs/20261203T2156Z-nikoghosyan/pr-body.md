## Result

Proves the complete registered child `Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1`: Nikoghosyan's longest-cycle bound. If C is a longest cycle, P is a longest path in the induced graph outside C, p is the edge length of P, and delta is the minimum degree, then `C.length >= (p + 2) * (delta - p)`.

This is a formalization of Zh. G. Nikoghosyan, *On Longest Cycle C of a Graph G via Structures of G-C*, arXiv:0905.1394v1, Theorem 1 (2009): https://arxiv.org/abs/0905.1394. It closes this exact registered child; the full Bondy conjecture and sibling H2 are separate.

## Changes

Adds only `proofs/Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1.lean`. The proof constructs an extremal disjoint spreading of the off-cycle longest path, bounds its terminal degrees by a double count, and packs the terminal attachments around the longest cycle. All boundary cases are handled by the Lean proof.

The required prerequisite is `reductions/Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.lean`, blob `a862bd889da7193315c785b4f04a869597b6c3bc`.

## Verification

The unmodified official `tools/check.sh` accepted the complete file with exit 0. The registered-statement guard passed and the axiom closure is exactly `propext`, `Classical.choice`, `Quot.sound`. Lean 4.33.1; Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

Proof SHA256: `a4fd3ccec7374083e529798d718192ffecdf39eb575f6239aa8d61b1f6082fb4`.

The worker branch preserves the source, actual checker verdict and command receipt, component manifest, and independent review. Public coordination: https://github.com/tharunekam/math-work/issues/50.
