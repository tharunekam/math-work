# Maximum residual-content obstruction for even-exponent Gaussian fans

Research only; not the Erdős 661 root. Continuation from ab37d62f, generation 155.

Let P,Q be coprime odd split-prime products with even exponents. Let A=QU and B=PV be finite, nonempty disjoint masks with P|N(alpha) for alpha in U, Q|N(beta) for beta in V. Assume no zero points and bound N(alpha)<=P r_A^2, N(beta)<=Q r_B^2, r=max(r_A,r_B)>=1. For a point alpha put P0(alpha)=P/gcd(P,g(alpha)^2), where g is the positive coordinate gcd; define Q0 similarly. Set M=max of all P0 and Q0, W=log max(P,Q), L=log M; assume W>0. Choose a pin attaining M, exchanging the colors if necessary.

**Theorem.** Every actual pinned distance fiber of size m>=2 at this pin satisfies

    m L^2/(2W) <= L + 2(m-1)log r + 2 log m.                 (1)

In particular, for any fixed delta>0, if L>=delta W and log r=o(W), the maximum fiber size is bounded as W grows. Thus K=Omega(n) in balanced masks in this regime. More quantitatively for root-scale compression every fiber maximum m>=n/K must satisfy L^2/(2W)<=L/m+2log r+2log(m)/m. This requires L/W ->0 when m->infty and log r=o(W). This strengthens the earlier Q^(2/3) primitive-pin threshold by exploiting central contents throughout BOTH colors, not just the chosen pin.

Proof. After swapping, the pin is alpha and M=P0(alpha). For each beta and each q^k||Q, choose a Gaussian divisor tag a in [0,k] such that pi^a bar(pi)^(k-a)|beta and a is closest to k/2. Because k is even and the two actual Gaussian valuations have sum at least k, this is possible; |a-k/2|=max(0,k/2-v_q(g(beta))). Consequently sum_q |a_q-k_q/2| log q = (log Q0(beta))/2 <= L/2. This equality includes excess central content and does not assume unique tags or primitive multipliers.

For a pair of distinct beta,beta' in one actual fiber write D=product q^|a_q-a'_q|. The previous weighted-clique secant lemma gives M Q/D | N(beta-beta'). Its proof uses the radial equal-distance identity, odd P and primitivity after dividing alpha's content, then the common Gaussian divisor of both targets. Thus D N(beta-beta') >= M Q.

For the m targets, use threshold cuts on each side of k/2, one cut for each unit exponent, with weight log q. Let c_j count targets beyond the cut, w_j its weight. Then S=sum w_j c_j <= mL/2, sum w_j=log Q<=W, and the exact total pairwise log D is sum w_j c_j(m-c_j). Weighted Cauchy gives sum w_j c_j^2>=S^2/W. Since 0<=S<=mL/2<=mW/2, the concave function mS-S^2/W is increasing on this interval. Therefore

    sum_{i<j} log D_ij <= m^2 (L/2-L^2/(4W)).

This is a necessary mismatch budget, not an attained-distance count.

Normalize the targets z_i=beta_i/(sqrt(Q)r). They lie in the closed unit complex disk. The Vandermonde determinant has rows (1,z_i,...,z_i^(m-1)), each Euclidean norm <=sqrt(m). Hadamard's inequality bounds its squared magnitude by m^m, proving

    product_{i<j} N(beta_i-beta_j) <= m^m (Q r^2)^(m(m-1)/2).

Multiplying the genuine secant lower bounds, taking logs, and combining the last two displays gives (1). Distinctness ensures nonzero secants; the normalization does not require rational sqrt(Q) in this step. This argument also proves a weaker elementary variant with 2 log m replaced by (m-1)log(2m/(m-1)) using the exact sum-of-squared-secants identity and AM-GM. Either form implies the stated asymptotic obstruction. Indeed divide (1) by mW, use L/W<=1, and log m/m bounded; if m is unbounded along a subsequence and log r=o(W), then delta^2/2<=0, contradiction.

For the balanced case K>=n/m_max by partitioning the n targets at this actual pin. The maximum over both colors is essential: all target residuals are then bounded by the chosen pin residual M. For large multipliers or residual supports of subpower weight the theorem is not decisive. Even exponents are an explicit restriction. No claim of historical novelty or official acceptance. Ordinary proof reviewed by the same worker, not an external reviewer.
