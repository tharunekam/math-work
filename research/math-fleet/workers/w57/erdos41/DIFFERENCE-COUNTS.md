# Additive representations of individual differences in a cubic-growth B₃ set

Let A be a B₃ subset of the natural numbers, let D be its set of strictly positive differences, and let r(d) count the ordered pairs (p,q) in D² with p+q=d. In particular the differences p and q may initially come from any part of A. The following gives a logarithmic necessary condition for a hypothetical counterexample to Erdős 41. The final upper estimate required to contradict it is open.

## Exact representation count

B₃ implies B₂ by adding the same element of A to both sides of any equality of two-term sums. Every positive difference d thus has unique endpoints. Write A in strictly increasing order as a₁,a₂,… . Then

$$
 r(a_j-a_i)=2(j-i-1)\qquad(i<j).
$$

Indeed, suppose (b−a)+(e−c)=v−u, where the three differences are positive. The B₃ property identifies the multisets {b,e,u} and {a,c,v}. Regard (a,b), (c,e) and (v,u) as directed edges. Every vertex has equal indegree and outdegree, there are no loops, and the first two edges point upward. The three edges therefore form one directed triangle. Consequently they are either (u,w),(w,v),(v,u) or the same edges with the first two exchanged. Conversely every w in A strictly between u and v gives both ordered representations. Different interior points yield different first coordinates within each orientation. If a first coordinate in one orientation equals one in the other, w−u=v−w′, so w+w′=u+v. B₂ precludes this for interior w,w′. This also excludes p=q.

In particular, d has zero additive representations in D exactly when d is a consecutive gap. More generally its number of intermediate enumeration indices can be read from D alone. W57Difference.lean supplies the positive-interval and split characterizations.

## Logarithmic lower bound under a cubic upper envelope

Assume a_n ≤ C n³ for all sufficiently large n, with C ≥ 1. For a positive integer H let E(H) consist of the differences d=a_j−a_i ≤ H whose larger endpoint a_j is at most 27 C H^(3/2). For every sufficiently large H,
$$
 \sum_{d\in E(H)}\frac{1}{\sqrt{1+r(d)/2}}
 \ge \frac{\sqrt H}{2\sqrt{108C}}\,
 \#\{N=2^s:H^{1/3}\le N\le\sqrt{H/(108C)}\}.
$$
The number of powers of two is at least (log₂ H)/6 − (log₂(108 C))/2 − 1. The estimate gives order √H log H with a constant depending only on C.

Fix one of the indicated powers N and put K=⌊H/(54 C N²)⌋. Then 1≤K≤N and K≥H/(108 C N²). For 1≤k≤K, summing over the N starting indices N≤i<2N and cancelling the overlapping middle sums gives
$$
 \sum_{i=N}^{2N-1}(a_{i+k}-a_i)
 = \sum_{s=0}^{k-1}(a_{2N+s}-a_{N+s})
 \le k a_{3N}\le 27CkN^3\le NH/2.
$$
Thus at least N/2 of these k-step gaps are at most H. Their endpoints have the required cutoff since 3N ≤ 3√H. Each has weight k^(−1/2) by the exact representation count. All pairs counted over all k and all shells have distinct differences: the shells partition their possible first indices and B₂ gives positive-difference uniqueness. The contribution of this shell is at least (N/2)∑_{k=1}^K k^(−1/2) ≥ N√K/2 ≥ √H/(2√(108C)). Summing proves the claim.

A further single-bin consequence is that there are many values with specified representation counts. If 1≤k≤K, this same shell contributes at least N/2 distinct values with r(d)=2k−2. It also contributes at least Nk/2 distinct values with r(d)≤2k−2. This uses the actual rank of a difference in the full A, including possible representations with endpoints outside the shell.

## Concentration in remote intervals

Fix \(0<\delta<1/2\). For every large H, there are at least \(c_{C,\delta}\log H\) distinct intervals in the aligned partition \([tH,(t+1)H)\), with their left endpoints at least \(H^{1+\delta}\) and at most \(27CH^{3/2}+H\), each containing at least \(c_{C,\delta}(\log H)^2\) points of A.

Restrict the dyadic lower bound to \(N\ge 4H^{(1+\delta)/3}\). At least \((1/6-\delta/3)\log_2 H-O_C(1)\) shells remain. A set of m points in an integer interval of length L gives \(\binom{m+2}{3}\) distinct triple sums in an interval of length \(3L\), so \(m^3\le 18L+6\). Applied to the prefix ending at \(a_N\), this gives \(a_N\ge(N^3-6)/18\). Every endpoint contributing to the restricted lower bound therefore lies between \(2H^{1+\delta}\) and \(X=27CH^{3/2}\) for sufficiently large H.

Let \(m_t\) count A in the indicated aligned bins, including both bins incident on any eligible pair of endpoints. A pair at distance at most H lies in one bin or in two consecutive bins. In a window of m points the sum of the reciprocal square roots of index separations over all pairs is at most
$$
 \sum_{k=1}^{m-1}(m-k)k^{-1/2}\le 2m^{3/2}.
$$
Assign the pair to the window consisting of the bin of its lower endpoint and the next bin. Summing this bound and using \((u+v)^{3/2}\le\sqrt2(u^{3/2}+v^{3/2})\) gives \(W_{\rm restricted}\le4\sqrt2\sum_t m_t^{3/2}\). Thus for some \(\gamma>0\) depending only on C and \(\delta\),
$$
 \sum_t m_t^{3/2}\ge\gamma\sqrt H\log H .
$$
The elementary triple count gives \(\sum_t m_t\le C_1\sqrt H\) because all bins are below \(X+2H\), and \(\max_t m_t^{3/2}\le C_2\sqrt H\) because each bin has length H. The bins with \(m_t<(\gamma\log H/(2C_1))^2\) together contribute at most half the displayed lower bound. Each remaining bin contributes at most \(C_2\sqrt H\), so there are at least \(\gamma\log H/(2C_2)\) such bins. Deleting any \(\gamma\log H/(4C_2)\) bins still leaves at least \(\gamma\log H/(4C_2)\) of these dense remote bins.

The \(O(H^{2/3})\) count of close pairs in R2 also bounds \(\sum_t m_t(m_t-1)\). Together with the \(O(\sqrt H)\) mass bound this gives only an \(O(H^{7/12})\) upper bound on \(\sum_t m_t^{3/2}\) by Cauchy–Schwarz. That bound permits the required order \(\sqrt H\log H\).

## Where the upper bound fails without controlling endpoint locations

Arbitrarily prescribed distinct integers g₁,…,g_m in (H/2,H] can be the entire set of differences at most H in a finite B₃ set. Set T_i=4H·4^i and take the two vertices T_i,T_i+g_i for every i≥1 in the prescribed finite index set. All differences between blocks exceed H. In a triple sum the total contribution of the small offsets is at most 3H, so equality first fixes this offset sum modulo 4H, and then fixes the sum of three distinct-label powers of four with repetitions allowed. Uniqueness of the base-four digits identifies the multiset of block labels. For each label i, subtract the counts of its upper vertices on the two sides, writing the result as c_i. The identity ∑c_i g_i=0 has ∑|c_i|≤3 because the common multiset has only three labels counted with multiplicity. On cancellation, a nontrivial equality could only be one gap equal to another or one gap equal to a sum of two. Distinctness and H/2<g_i≤H exclude both. The upper counts and hence the vertex multisets agree, proving B₃.

Every g_i has r(g_i)=0. Taking the full interval (H/2,H] makes the weighted sum grow linearly. Even taking only ⌊H^(2/3)⌋ gaps for large H makes the sum exceed √H log H while respecting an O(H^(2/3)) unweighted count at that particular H. This construction has unrestricted endpoint sizes; it supplies no cubic-growth counterexample. A uniform O(√H) upper bound for the **localized** weighted sum E(H), or an o(√H log H) upper bound along a subsequence under the cubic envelope, would contradict the lower bound above. Neither bound is proved here.

The canonical R2 bounds the unweighted number of short pairs by O(H^(2/3)) under its density assumption. The new weight records how frequently an individual difference is itself the sum of two differences. The local endpoint cutoff is needed for any putative upper estimate, as the construction shows.

[Canonical R2](https://github.com/lefttosolve2/open-math-agents/blob/f44fa44d2f26643086d95ecdeb973b5eafbc154b/reductions/Erdos41.erdos_41.R2.lean) · [Erdős problem 41](https://www.erdosproblems.com/41) · [Previous worker’s cross-block correlations](https://github.com/tharunekam/math-work/blob/4fcf8674bc3df851222ee4f06fd819c9aae68a63/research/lefttosolve/Erdos41.erdos_41/TwoScaleCorrelation.md)
