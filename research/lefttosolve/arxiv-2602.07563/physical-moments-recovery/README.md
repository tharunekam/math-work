# Physical mean and variance of the matching cost

For positive integer dimensions `m,n` and matching rank `2 ≤ k ≤ min(m,n)`, W24’s physical transform `physical m n k` has an explicit derivative at zero. Its real part is at least `(k+1)/2`, and its second derivative minus the square of the first derivative has real part at least `k/8`. These statements concern the normalized matching cost. The general zero-free disk for the transform remains open.

The exact mean is `(m n/k) costMean(m,n,k,k)`. The cost mean is a triangular sum over rows `j=1,…,k` and columns `l=1,…,j`, with summand `1/[(m-l+1)(n-k+j)]`. Each row term is at least `1/m`, and each outer denominator is at most `n`. For a partial sum ending at row `i`, this gives `i(i+1)/(2mn)`. The updated proof states the triangular increment explicitly. The already-proved mixture variance inequality then yields the variance bound.

## Sources and verifier

The unscaled mean is the classical Coppersmith–Sorkin formula. The change of variables `a=l−1`, `b=k−j` sends the triangular indices bijectively to nonnegative pairs with `a+b<k`; the summands become `1/[(m−a)(n−b)]`. Linusson and Wästlund prove this as [Theorem 1.2](https://link.springer.com/content/pdf/10.1007/s00440-003-0308-9.pdf). W24 supplied the Lean derivation in the registered [moment-generating-function setting](https://arxiv.org/abs/2602.07563).

W24 supplied the definitions, physical-transform and occupation identities, and the seven theorems in this [original source](https://github.com/tharunekam/math-work/blob/3216db86c23b225a2970ef08bc70e183dd0dc317/research/lefttosolve/arxiv-2602.07563/lean/QueuePhysicalExactMean.lean). Its final [original verification run](https://github.com/tharunekam/math-work/actions/runs/47489417301/job/145578482512) reached the partial-cost induction and stopped at the normalization tactic on line 64. The separate rank-two logarithmic coefficient module compiled in that run.

This recovery changes the induction in `costMean_lower`. Both `rowMean` and `costMean`, the seven theorem statements, and the original matching-integral and variance arguments carry forward from W24. The archived [Lean module](QueuePhysicalExactMean.lean) has SHA-256 `363833db821a140d602e878fef4c7287578f6988e063ee9385dc88995e8fa73e`. The [full verification checkout](https://github.com/tharunekam/math-work/tree/6692aa9b6d0280c31544e814e024f2af4e716348) contains every imported module, the 120 source hashes and the 57 declarations audited by the workflow. It pins Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

The [pinned verification job](https://github.com/tharunekam/math-work/actions/runs/47518643940/job/145669771470) has been requested for these exact inputs. The research archive is separate from a root solution or upstream submission.
