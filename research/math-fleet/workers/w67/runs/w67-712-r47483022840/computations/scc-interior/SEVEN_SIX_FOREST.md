# The seven-large, six-small stationary case

For the normalized finite stationary square-cover problem with coefficient eight, assume a support-minimal strict violation whose larger part A has seven vertices and whose B part has six. SEVEN_SIX_QUARTILES.md gives exactly three A weights at least 1/4, and the same holds for exactly one B weight w, the largest one. It also gives A<13/4 and 11/8<B<19/10. This note excludes this last case.

## Reserving explicit residual variance

Let \(D_A=\sum_{i\in A}p_i(1-U_i)_+^2\) and define \(D_B\) symmetrically. In the two instances of (3) from VARIANCE_DUAL.md with positive prices a,b, use the prefix scalar prices \((3-\eta_B-b/2)/a\) and \((3-\eta_A-a/2)/b\). Any \(0\le\eta_A<K_A=(6-a)/2\) and \(0\le\eta_B<K_B=(6-b)/2\) are allowed. The resulting old source score, including the reduced penalties from RETAINED_SOURCE_VARIANCE.md, can be increased by
\[
 \eta_A\left(D_A-\frac{b^2}{12K_A(K_A-\eta_A)}\right)
  +\eta_B\left(D_B-\frac{a^2}{12K_B(K_B-\eta_B)}\right).
\]
Indeed the two priced prefix inequalities now spend \(3-\eta_A,3-\eta_B\) on the residuals. Relative to the old score their constant terms decrease by the two explicit rational fractions times the corresponding reserves. Returning the reserved residuals proves the identity. This is valid at arbitrary finite supports, with both masses at least one.

Let S be the A out-neighbours of w, of total mass x, and let \(d=(1-B+w)_+\). For each vertex in S its outgoing mass is at most B−w. Hence \(D_A\ge xd^2\) and \(D_B\ge w(1-x)_+^2\). The stationary first-moment caps \(Z_A,Z_B<1/3\) also imply \(xd<1/3\) and \(w(1-x)_+<1/3\).

For two A vertices i,j whose three products \(p_i p_j,wp_i,wp_j\) exceed 1/4, membership in S is the same. Their first product implies \(p_i+p_j>1\). Apply the two-owner square lemma in the owner-square source-marginal proof (Git blob 4e27b35bdcfbaf8fd8e0d9ed83dd2b1ab416e21f) to the pair. The direction is uniform even if other pairs among the three largest A vertices do not satisfy that condition.

## Exact rational verification

Partition B, w, the sum T of the smallest four A weights, and each of the largest three A weights as recorded in the forest. For each of the eight masks on the top three, discard inconsistent pairs by the preceding lemma. If an interval has lower bounds \(l_i\), upper bounds \(h_i\), upper \(T_+\) and lower \(w_0,d_0\), then
\[
 \max\left(\sum_{i\in S,\ i<3}l_i,1-1/(3w_0)\right)
 \le x \le \min\left(T_++\sum_{i\in S,\ i<3}h_i,1/(3d_0)\right).
\]
The last upper constraint is omitted if \(d_0=0\). These give explicit lower bounds on both variances. Use the same water-filling upper bound on the source penalties as in SEVEN_SIX_QUARTILES.md. In addition, the first three A weights have total at least \(A_- - T_+\) and the last four have total at least \(\max(T_-,A_- -\sum_{i<3}h_i)\). Therefore one may take the better of one water-fill and separate water-fills on those two groups.

The file seven_six_forest.json gives the pre-order tree. Internal value −1 splits the next variable into all its closed subintervals. Every cell bound and reserve value is checked in exact rationals. For efficiency the reserve is picked from multiples of 1/100 by binary search on the rational forward difference of its concave gain. Each surviving orientation mask is priced separately. The 5,237 nodes include 434 internal nodes, 4,004 empty leaves and 799 price leaves, with minimum strictly greater than one. Run node verify_seven_six_forest.mjs. The independent scalar proof is above. This excludes the seven-large/six-small support pattern and leaves the unrestricted block problem open.
