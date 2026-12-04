# Relative-sign verification for the two-place census

At either end of the conic, write w for the locally chosen square root of D. The tested sign concerns the ratio y/h. If y/h approaches σw for σ=±1, then y−σh w is the cancelling factor and y+σh w is the factor with a nonzero leading term. For the nth power write
    y_n + h_n w = (y + h w)^n,   y_n − h_n w = (y − h w)^n.
Thus y_n−σh_n w remains the cancelling factor and y_n+σh_n w remains the noncancelling one. In particular y_n/h_n approaches σw for every positive n. For σ=−1 at zero and n=2, one directly obtains y₂≈2h²w² and h₂≈−2h²w. The orientation at infinity is preserved by the same argument.

The audited source tests every rational coefficient at both ends on every actual kernel vector, before any norm, descent or sampled-square rejection. This includes 100 reused powers and 66 even exponents with negative relative sign. The direct mode rebuilds each matrix separately and never uses a power. The two modes agree on all 172 degree/mask/sign cases and the same 202 signed rational candidates. Each mode passes 4984 coefficient equalities on 109 vectors. Both recover only the nonconstant section (c−51)/50. The full original records agree with the explicitly checked shortcut mode.

Run python compare.py to reproduce receipt.json. audited_conic.py --no-reuse emits the full separate-matrix response. Its digest and the shortcut-mode response's digest are in the receipt. This audit concerns the preceding conic family and the hypotheses of its original theorem. It does not address incidental square values of a rational expression whose product is generically nonsquare.
