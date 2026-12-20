# Sharper middle-order Fourier bounds; independent dyadic and direct replay

Scope: cleanup:erickson-middle-fourier-dyadic-audit-20261209. Claim 270a9a800d34ef8080bd0236fa5661ea02916d1e.
Pinned input: c327a593b901457da0c4ad987c5f7d2a65da2348, research/math-fleet/workers/w842/support/middle-order-intervals-20261208/orders.json, Git blob 10fcf63785a88b98f9358c136100c59a0b1bdcff.
Original construction credit remains with Stacey, Weidl, Ranđelović, @ordinarybob and the W842 contributors. This support packet changes only the sufficient occupancy threshold, not the underlying construction.

The existing middle-order argument uses 74 labels with seven slots and q-74 with six slots, M=6q+74. It upper-bounds conflict expectation by 72M/(M-1)<73 and dense expectation by 1. We can retain at least 6q positions whenever the sum is strictly below 75: the integer-valued number of bad configurations is then at most 74 for some sample. Delete one surviving position per surviving bad configuration.

## Uniform sharper conflict bound

The agreement probability between two distinct positions in one role is p=(30q+888)/(M(M-1)), because 74 labels contribute 42 instead of 30 ordered agreeing pairs. The four independent role permutations give conflict probability (2p-p^2)^2<=4p^2. Thus the expected conflict count is at most C(q)=2M/(M-1)*((30q+888)/M)^2. Since (30q+888)/M=5+518/M, both positive factors are decreasing in q. For q>=Q, C(q)<=C(Q). The verifier uses dense expectation budget 75-C(Q), strictly positive.

## Uniform sharper concentration

Use the same x, Y and Q as the original row, y=YQ/q, B_i=(1+x)^i-1, Z_i=1+y B_i, and z_i=1+Y B_i. For the tilted integer variables the sum V of p_0 p_1 is
V=x y [6(q-74)/Z_6^2+7*74/Z_7^2].
Since Z_i<=z_i and q>=Q>=74, this is bounded below by
V_* = xYQ min(6/z_6^2, [6(1-74/Q)/z_6^2+7(74/Q)/z_7^2]).
Indeed the bracket after substitution is affine in 74/q and its minimum over [0,74/Q] lies at an endpoint. The bound is uniform and at least the old V_0=6xYQ/z_7^2. The Fourier inversion inequality in the cited ratio100-mixed-intervals proof actually gives mass <= sqrt(pi)/(2 sqrt(2V)), not merely 1/sqrt(2V). Raising to the fourth power gives pi^2/(64 V^2) < (121/196)/(4 V_*^2) using pi<22/7. No extra independence beyond the original four role sampling is required.

The improved dense expectation bound is the original E(q) with V_0 replaced by V_* and multiplied by 121/196. Its monotonicity follows verbatim from the original derivative argument, since both factors are constant in q. Recheck S+2Q(YB_6)^2 < 18rQ/(6Q+74) for each newly selected r. If the improved E(Q)<75-C(Q), the deletion argument yields the same required 6q supports, with no r supports in S anchors. The original palette proof then gives every total c>m on the enlarged endpoint m<=T(k+1)-2(r-1)+1, restricted to the original triangular interval; earlier offsets still handle the first four targets. No new global all-total coverage is asserted because the owner's later twin-path and affine constructions already cover these values.

## Reproducible arithmetic

The verifier independently checks all 96 original bounds by 128-bit fixed-point upward rounding of every rational factor, every multiplication and every binary exponentiation. For positive values, ceil(A*B/2^128) is an upper fixed-point product, and induction proves upper bounds for all powers. The denominator binomial is exact; the recurrence checks integrality at each step. A second direct cross-product (no rounding) checks both the original and selected improved inequalities. The input domain and previous 5618-target gain are checked. The same x and Y are held fixed; the new search lowers r until the first failed sufficient test, not a proof of global optimality.

Results: 64 orders improve, 128 extra target values relative to the 96-order table alone, 352 dyadic bound tests and 192 direct cross-multiplications. Run node verify.mjs from this directory. The source was executed in connector JavaScript, not native Lean or Node. Independent human/agent review and owner integration remain required. No submission or kernel acceptance is asserted.
