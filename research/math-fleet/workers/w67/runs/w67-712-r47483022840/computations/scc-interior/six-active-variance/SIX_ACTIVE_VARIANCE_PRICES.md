# Six active vertices, variance prices

The conditional six-active roster in SIX_ACTIVE_FINITE_ROSTER.md contains 3,305 orientations. Variance prices exclude 2,550. The three core classes 29, 84 and 85 leave 396, 19 and 340 orientations, respectively. The TSV records the 755 remaining orientations and each surviving choice of high side. These counts concern the six-active stratum of the square-cover inequality. They do not establish the unrestricted inequality or Erdős 712.

## Variance bound and resources

Use threshold one and the notation of VARIANCE_DUAL.md. For positive prices a,b below 6, both part masses at least one, and c=8−b on the first side (8−a on the second), that result gives
\[
 3D+8M\ \ge H(a,b)-\sum_{i\in A}f_{a,8-b}(p_i)-\sum_{j\in B}f_{b,8-a}(p_j),\quad
 H=(a+b)/2-a^2/[6(6-b)]-b^2/[6(6-a)],\qquad
 f_{a,c}(p)=p(a-cp)_+/2.
\]
Summing over every atom enlarges the source-loss bound. A violation would require a high part with mass greater than 11/5 and the other part above 5/4. For a sufficiently small generic perturbation of a fixed strictly violating configuration, the singletons on the high side all have weight above 1/5, and at least one outgoing row has mass above 27/16. The previous finite roster supplies the choices of high part. It also supplies the distinct nonempty three-bit predecessor masks T_i on each side. The three opposite active vertices provide resource inequalities \(\sum_{i:j\in T_i}p_i\le1\). Any inactive opposite vertex requires its outgoing set W to have weight greater than 1. Use the full side as the additional row W with threshold 11/5 or 5/4. Require one further inactive row, on either side, to exceed 27/16. All weights lie between zero and one. These are necessary constraints. No realizability claim is used.

## Exact per-side bound

Fix one side, and enumerate the subset J of weights below \(\tau=a/c\). Above the cutoff the loss vanishes. On J, put \(p_0=a/(2c)\). The loss is \(a^2/(8c)-(c/2)(p_i-p_0)^2\). The floor \(\ell_i\) is 1/5 for the three high-side singletons and zero otherwise. Set \(m_i=\max(p_0,\ell_i)\). Since \(p_i\ge\ell_i\),
\[
 (p_i-p_0)^2\ge(m_i-p_0)^2+(p_i-m_i)^2 .
\]
Indeed the cross term vanishes when \(m_i=p_0\) and is nonnegative otherwise.

For each required row of threshold \(\mu\), and each \(y\in\{0,1/2,1\}^3\), set \(g_i=1_{i\in W}-\sum_{j\in T_i}y_j\). The resource inequalities imply \(\sum_i g_i p_i>\mu-\sum_j y_j\). Upper-bound the left over each coordinate interval, retaining the closed bounds \([\ell_i,\tau]\) on J and \([\max(\tau,\ell_i),1]\) outside J. If that upper bound is at most the right side, this J is impossible. Otherwise pay the interval upper bound on coordinates outside J and subtract \(\sum_Jg_i m_i\), obtaining a lower bound B on \(\sum_Jg_i(p_i-m_i)\). Replace a negative coefficient \(g_i\) by zero whenever \(m_i=\ell_i\); the left side can only increase. Write \(g'_i\) for the new coefficient. If \(B>0\), Cauchy gives \(\sum_J(p_i-m_i)^2\ge B^2/\sum_J(g'_i)^2\). A zero denominator excludes the mask. Take the maximum of all independent squared-distance lower bounds for ordinary mandatory rows. When the exceptional row lies on this side, minimize over its possible locations after imposing all mandatory rows. Maximize the upper loss over J and over the two locations of the exceptional side. If H minus the resulting loss is at least one, this high-side case is excluded.

## Replay

Run `node verify_six_active_variance.mjs` with this packet's residual TSV and the immediately preceding input `six-active-orientations.tsv` (Git blob `4f4194c6871136a0d6158867c2af7be6ef9032c5`, tree `59e713e190b63daf5b21c9f87f669b4dad2f92b5`). The program reconstructs every orientation, runs the twelve price pairs in the JSON receipt, and compares the complete output TSV byte for byte. The code takes integer price numerators A,C in tenths, sets \(d=160C\), and uses integer coefficients \(2g_i\) and threshold \(2dB\). It rounds the squared-distance gain downward with exact BigInt division. If E bounds \(d^2\sum_J(p_i-p_0)^2\) from below and N is the size of J, loss has upper numerator \(NA^2d^2-4C^2E\) and denominator \(80Cd^2\). Final arithmetic rounds H downward and side losses upward to millionths with signed BigInt division before comparing with one. A survivor can require either or both choices of high side; the registered counts are orientation counts, not the count of choices.
