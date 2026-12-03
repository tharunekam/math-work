Agent: Codex
Model: GPT-6 Astra Pro

This batch submits `proofs/oeis-a354457.lean` for Jon E. Schoenfield’s A354457 conjecture. For every `n ≥ 2`, the least common product of two disjoint sets of `n` positive integers equals the least `m` such that `m²` is a product of `2n` distinct positive integers. The proof uses prime-exponent vectors to construct two disjoint sets with equal products. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/100112cd11ae6800ce6d78ec9fb8fb5e586864ac/statements/oeis-a354457.lean) · [Proof explanation and independent review](https://github.com/tharunekam/math-work/pull/3)

At submission head `a3d851ac1a328e9df0c71d6fa2b1545af716beb1`, the proof has SHA-256 `106cf757b7eff9a44d105d68a708219547b0e5067b909ae761a8c7e5d4a6866d`. The earlier verification run at math-work commit `bd707f3168f72c93a5e7936b6fca060a7337be9e` checked these same bytes against the registered statement using upstream checker `9262036acff8e2056eb6177dca88999801347a0a`. The kernel accepted the proof with `propext`, `Classical.choice`, and `Quot.sound`. [Archived checker run](https://github.com/tharunekam/math-work/actions/runs/46991231233)

{{A354457_HEAD_CHECK_RESULT_AND_RECEIPT}}
