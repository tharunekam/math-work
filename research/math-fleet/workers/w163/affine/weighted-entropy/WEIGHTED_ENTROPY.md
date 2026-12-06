# Tilted pencil partition functions and a weighted crossing entropy theorem

This is a strict strengthening of FOUR_CROSSING.md, not a solution of the Erdős 161(i) root. The improvement uses a Gibbs weight on **nonpencil deviations**, which had been ignored by the unweighted conditional-count argument. All local numerical inequalities below are checked by exact integer arithmetic in audit.js (block-first enumeration), independently of the earlier bit-mask enumeration.

## 1. Local weighted counts and simultaneous-pencil inequality

Use the notation and gauge reductions of PENCIL_ENTROPY.md and TWO_PENCIL.md. For a normalized admissible graph on a linear 3-space W, a block is a deviation if it is not the complement state of the old template. Write r for its total number of deviations. For a pencil l and a fixed key a, define

    C*(W,l,a) = sum over admissible nonpencil completions x of 3^d(x) 4^(4-d(x)),

where d counts deviations on the four nonpencil blocks, not on the three fixed pencil blocks. Thus the weight is exactly 4^4 (3/4)^d. This does not count the fixed coordinates a second time. It is invariant under the simultaneous Cayley gauge, because that gauge adds the same bit to the old template sign and all three edges of each block. It also respects GL permutations. All admissible keys have positive C*, since the unweighted count is positive and all weights are positive.

For an admissible h on W put J*(h) = product over its seven pencils of C*(W,l,a_l(h)). Exact enumeration gives

    J*(h) * 70^r <= 127714^7 * 57^r.                  (1)

This is checked for every admissible graph of the two canonical syndrome types (a third representative independently verifies the same nonzero-syndrome table). The maximum across both types at each r is recorded in audit-receipt.json; the r=0 maximum is 127714^7, attained by the all-complement graph in the zero-syndrome type. The seven-state enumeration checks 823543 possible anchored assignments for each representative, and filters the seven remaining affine-plane constraints. It evaluates the first three of each plane's triangle parities, which suffice since the XOR of all four is zero. The complete table was independently reproduced by enumeration over all 2^21 normalized graphs, checking all 14 plane constraints, rather than prefiltering the anchored block states. All product comparisons use BigInt.

## 2. Crossing penalty in the tilted measure

We cannot multiply the previously computed unweighted crossing penalty into a tilted count. Instead, in a fixed H,Q fiber and fixed lower blocks, take the four independent row distributions proportional to their local weights 3^d 4^(4-d). In the same one-of-three quotient-edge slice of FOUR_CROSSING.md, the exact minima for the probability of either bit value after conditioning on j other slice bits, over all realizable conditions, are

    j=0: 22797/87538
    j=1: 2592/24102
    j=2: 1296/17289
    j=3: 0.

The minimum positive probability of a whole slice assignment is 162/93066. Each prescribed bit value leaves at least six possible assignments of the other three coordinates. Support is unchanged from the unweighted case, since all weights are strictly positive. The three representatives t=0,1,8 give the exhaustive pencil types by the gauge and GL reductions already proved. The audit compares every positive conditioning with the displayed rational minima and finds equality for each of the first three minima and the positive full-slice minimum.

Write a_j for the first three minima, b=162/93066. For the first three columns condition on their ACTUAL preceding values, not simply on the event that they were safe. Given those values the rows remain independent, so the forbidden complementary pair has probability at least 2 a_j^2(1-a_j)^2. Averaging over all preceding safe values gives survival at most the product of the three complementary probabilities. For the fourth column the row-pair mismatch argument of FOUR_CROSSING.md supplies at least 288 distinct matrices that match a forbidden fourth column but avoid all three earlier forbidden columns; each has tilted product probability at least b^4. Thus the total weighted completion count Z*_Q of the coupled fiber is bounded by

    Z*_Q <= F* product_rows C*,
    F* = product_{j=0}^2 (1 - 2 a_j^2(1-a_j)^2) - 288 b^4
       = approximately 0.9000123343957429 < 901/1000.          (2)

No claim of independence between columns or between slices is used. This proof covers empty row sets trivially. The exact rational comparison is recorded in the audit. For the old unweighted factor F, the same integer audit verifies F < 886/1000.

## 3. Finite global entropy theorem

Fix N=2^m, m>=4, B=(N-1)(N-2)/6, p_H=3(N-2)/2-2, q_H=(B-p_H)/16. For a nonempty normalized fully suppressing family, choose G uniformly, write h=H(G), and let delta be its average deviation probability over the B blocks.

For each fixed H and chosen pencil direction l, condition on all lower-rank blocks. Within any fiber Q let D_Q be its number of deviations among the sixteen rank-two blocks, and let w_Q(x)=4^16(3/4)^(D_Q(x)). The product of the four local row weights is exactly w_Q because the rows partition these sixteen blocks. For any conditional law on the allowed coupled completions, Gibbs' entropy inequality gives

    H(X_Q | lower) <= log2 Z*_Q - 16 log2 4
                     - E[D_Q | lower] log2(3/4).

This follows directly by nonnegativity of relative entropy to the law proportional to w_Q. Apply entropy subadditivity across Q, then average over (H,l). By the uniform flag count in TWO_PENCIL.md, the sum of log C* averages to (4q_H/7) E log J*. The lower-rank entropy averages to at most p_H f(delta), where f(delta)=h_2(delta)+delta log2 6. Also E r=7delta and the average sum of D_Q is 16q_H delta, by uniform block incidence. These expectations use no independence of G, of its blocks, or of quotient fibers.

Using (1) and (2) yields the simultaneous finite bounds

    h <= p_H f(delta) + 4q_H [log2(127714/256)
                     + delta log2(57/70) - 4 delta log2(3/4)]
                     + q_H log2 F*,                          (3)

    h <= p_H f(delta) + 4q_H [log2 1257 - delta log2(6/5)]
                     + q_H log2 F.                           (4)

The second is the prior unweighted inequality with the nonnegative syndrome term omitted; no multiplication of tilted and unweighted factors has been attempted.

For delta <= 163/200, use (3), f<=log2 7, and F*<901/1000. The coefficient of delta is positive, since 57*4^4>70*3^4. For delta >= 163/200 use (4) with F<886/1000, whose coefficient of delta is negative. Dividing the two q_H coefficients by 48, each is strictly smaller than 251/300. There is no reliance on decimal approximations: after multiplying the logarithmic comparisons by 2400 and exponentiating base two, the required exact integer inequalities are

    127714^200 * 57^163 * 4^652 * 901^50
      < 2^2008 * 256^200 * 70^163 * 3^652 * 1000^50,
    1257^200 * 5^163 * 886^50
      < 2^2008 * 6^163 * 1000^50.

Both pass in the executable audit. Hence for every old template (empty family trivial),

    h <= p_H log2 7 + 3(B-p_H) * 251/300.

Add N-1 bits for unrestricted graphs. In particular the universal asymptotic deficit per normalized edge is at least **49/300 = 0.1633333333... bits**, strictly stronger than the previous 0.1588306495. Using the exact two affine bounds and their intersection numerically gives about 0.16356297, but the rational bound above is the stated certified consequence. For comparison, the finite tilt proof alone does not prove absence of fully suppressing graphs.

## 4. Next mathematical step and verification scope

The weighted law is a new lever: use separate block-state weights or syndrome-dependent tilts, or combine the full three-slice quotient fiber with a single joint tilted partition function. A cardinality/entropy deficit bounded away from zero still allows exceptionally low-entropy explicit families; it cannot by itself decide the asymptotic Ramsey exponent. Do not treat this result as a prize solution or an original upstream credit. The analytic entropy/geometry theorem is not fully formalized; the Lean companion only checks the Boolean/finite arithmetic components. The independent block-first audit verifies all 968547 admissible graph weighted products and 666792 conditional tests, using exact integers. The earlier all-graphs enumeration and this audit agree on both syndrome tables and the weighted minima.

Standard Gibbs relative entropy, entropy subadditivity and previous quotient geometry are used. No external originality claim. No root checker or upstream filing. Preserve the W99 solved-elsewhere exclusions, and do not duplicate W72 or W120 filings.
