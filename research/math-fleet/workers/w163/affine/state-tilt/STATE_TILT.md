# Two-state Gibbs tilt: uniform ratio cancellation

Continuation of WEIGHTED_ENTROPY.md. This is a stronger degree-free entropy obstruction to complete anchor suppression, not a proof of the original Erdős 161(i) root.

For a normalized graph on a 3-space W, classify each of its seven direction blocks by the Hamming distance d in {0,1,2} from its relative complement state. Distance 3 is the forbidden anchor state. Assign the integer weights w(0)=500, w(1)=479, w(2)=470. These classes and weights are invariant under the simultaneous Cayley gauge and GL permutations of the prior pencil theorem. Unlike the previous tilt, one-bit and two-bit deviations receive different weights.

For each pencil l and fixed admissible key a define C_w(W,l,a) as the sum over all admissible four-nonpencil-block completions of the product of their four weights. For a fully suppressing local graph g define J_w(g)=product_l C_w(W,l,a_l(g)), and P_w(g)=product of w(d) over its seven blocks.

**Uniform ratio inequality.** For every such graph, independently of old syndrome,

    3 J_w(g) <= 4 * 2^70 * P_w(g)^4.                 (1)

The exact enumeration in audit.js checks this inequality for all 968547 admissible graphs among three canonical local types t=0,1,8 (the full 2^21 edge vectors enumerated for each type). All local sums are exact safe integers: each weight product is at most 500^4, and even 4096 completions give less than 2^53. All ratios and products use BigInt, with no floating-point comparison. The largest ratio is attained at t=1, g=440100, with four distance-one blocks and three distance-two blocks; the exact maxima by (d1,d2) appear in audit-receipt.json. An independent C++ histogram enumeration, using one coefficient for each of the fifteen (d1,d2) possibilities among four blocks, was used for numerical parameter selection, not for the exact certificate.

For the four independent row distributions tilted by these same weights, a single quotient-edge slice has exact conditional bit-value minima, after j other bits are fixed, of

    j=0: 13091080230286/47111723363853 >= 277/1000,
    j=1: 1591542087200/13567043355975 >= 117/1000,
    j=2: 795771043600/9527157080395 >= 83/1000.

These are measured over both values, all realizable conditionings, all keys and slices and all three pencil types. The audit tests 24696, 148176, 296352, 197568 conditions for j=0,1,2,3 respectively; the j=3 minimum is zero. Exact bit-slice sums are checked against local completion weights. Gauge transformations only toggle and permute selected bits. Use just the first three crossing columns; conditioning on their actual values preserves the four row distributions' independence. Each forbidden complementary pair has conditional probability at least 2a_j^2(1-a_j)^2, by the AM-GM argument in FOUR_CROSSING.md. Hence

    F <= product_{j=0}^2 (1-2a_j^2(1-a_j)^2)
      = 111215018240353887453085982276935519/
        125000000000000000000000000000000000
      < 895/1000.                                    (2)

No fourth-column penalty or cross-slice independence is required.

**Global cancellation.** Let B=(N-1)(N-2)/6, p_H=3(N-2)/2-2, q_H=(B-p_H)/16. For each fixed (H,l), condition on lower-rank blocks; the tilted product weight on each fiber is the product of w(d) on its sixteen rank-two blocks. Gibbs' inequality, using the coupled fiber partition function bounded by F times its independent row partition function, gives

    h <= p_H log2(7) + (4q_H/7) E log2 J_w
                      + q_H log2 F
                      -16q_H E_{U,G} log2 w(d_U).

Here the average is over uniform (H,l), and the flag and block incidences are those established in TWO_PENCIL.md. In particular E log2 P_w=7 E_{U,G} log2 w(d_U), by uniform 3-space incidence. The last term therefore cancels *exactly* the weight correction in (1):

    h <= p_H log2(7) + (4q_H/7) log2((4/3)*2^70)
                      + q_H log2(895/1000).

This avoids the earlier deviation-density split and does not need an upper or lower bound on the two individual deviation frequencies. Since 3(B-p_H)=48q_H, the normalized-edge coefficient on this term is less than 167/200. The exact integer comparison, multiplying by 33600 and cancelling 2^28000, is

    4^400 * 895^700 < 3^400 * 1000^700 * 2^56.

Consequently h <= p_H log2(7)+3(B-p_H)*167/200. Add N-1 switch bits for the unnormalized family. The asymptotic entropy deficit is at least 33/200 = 0.165 bits per normalized edge, strictly improving 49/300. All inequalities are finite with explicit constants; the normalized asymptotic conclusion follows because p_H/B tends to zero.

**Scope.** Exact computational audit plus analytic proof. The Lean helper checks the table ratios, marginal comparisons, and final integer arithmetic, not the full enumeration or global entropy argument. No original root solution, no stock root checker, no publication claim. Low-entropy constructions remain possible under this count bound. Next: exploit nonlocal constraints or structure, rather than continuing to optimize a constant that alone cannot decide the Ramsey exponent. Standard relative entropy and the previously proved flag decomposition are used; no external novelty claim. Preserve W99 historical exclusions and do not duplicate W72 or W120.
