# Ordinary windows of any prescribed subpower multiplicative width

Let h:[2,∞)→[1,∞) satisfy h(x)=o(log x). There is a single set S⊂N₀ and unbounded integers X_j such that

    sup_{X_j≤n≤X_j exp(h(X_j))} |r_S(n)/log n−π| → 0.

In particular, one can take h(x)=(log x)^0.99, or log x divided by any specified factor tending to infinity. This gives larger windows than cyclic-and-integer-windows.md. The construction uses an ordinary Bernoulli model on the much shorter quotient, where uniform concentration is affordable. It does not ensure uniformity between the windows.

For large integers M put H_M=max(log log M, sup_{M≤x≤M²} h(x)); h(x)=o(log x) implies H_M=o(log M). Choose a real μ(M)→∞ so slowly that μ(M)H_M=o(log M), for instance μ=sqrt(log M/H_M). Let λ=log M/μ. Thus λ→∞, H_M=o(λ). Theorem (3) of all-cyclic-moduli.md supplies D⊂Z/MZ with r_D(r)=(1+o(1))μ uniformly. Use its least representatives in [0,M).

Put Q=ceil(λ²)+2, X=MQ and R=ceil(Q exp(H_M))+2. For large M, X≤M² and log R=o(λ). Independently choose each integer i∈[0,R] for a finite set B with probability p_0=1 and p_i=min(1,sqrt(λ/i)) for i≥1. The following uniform estimate holds for Q−1≤q≤R:

    E r_B(q)=(π+o(1))λ.                                         (4)

Indeed, discarding the endpoints 0,q temporarily, the sum of the unclipped products is λ Σ_{1≤i<q} 1/sqrt(i(q−i))=λ(π+o(1)), uniformly as q≥Q−1→∞. The Riemann-sum limit follows for instance by splitting off i≤δq and q−i≤δq, of total mass O(sqrt δ), and then letting δ→0. Clipping affects only i<λ or q−i<λ, changing the mean by O(λ sqrt(λ/q))=o(λ), uniformly since q≥λ². Restoring endpoints and accounting for the diagonal contributes O(1). The diagonal in E r_B has marginal p_{q/2} rather than p_{q/2}² when q is even.

At a fixed q the indicators from distinct unordered off-diagonal pairs are mutually independent, because their indices are disjoint. The number of ordered off-diagonal representations is twice the corresponding sum of independent Bernoulli indicators, and the diagonal adds at most one. For η=(log R/λ)^(1/4), the usual Chernoff bound gives P(|r_B(q)−E r_B(q)|>ηλ)≤2 exp(−cη²λ) for large M and an absolute c>0. Here η→0 and η²λ/log R→∞. The union bound over Q−1≤q≤R shows some realization with r_B(q)=(π+o(1))λ uniformly over this whole quotient interval.

Form the finite integer set A={d+Mb:d∈D, b∈B}. For n=qM+r, let L(r) and U(r) be the respective numbers of pairs of least representatives summing to r and to r+M. Then L+U=r_D and the ordinary representation identity is exact:

    r_A(n)= r_B(q)L(r)+r_B(q−1)U(r).

For X≤n≤X exp(h(X)), both quotient indices lie in [Q−1,R], since h(X)≤H_M. Their relative approximation is uniform and L,U are nonnegative. Consequently r_A(n)=(π+o(1))λμ=(π+o(1))log M. Also log n=log M+O(log Q+H_M)=(1+o(1))log M uniformly, proving the finite-window claim.

Finally choose a subsequence of M so large relative to the previous frozen endpoint Y that (Y+1)/log M→0 and each new window is above Y. Copy the finite construction on (Y,upper endpoint of the new window] while preserving [0,Y]. Altering this prefix in the finite construction changes each ordered count by at most 2(Y+1); subsequent stages cannot change counts in earlier windows. The union of the stabilized prefixes proves the single-set theorem. One can obtain any prescribed positive constant in place of π by multiplying λ by a fixed positive factor and adjusting Q and R accordingly.
