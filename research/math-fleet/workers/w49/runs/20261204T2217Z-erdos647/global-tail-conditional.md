# A conditional divisor bound on the whole tail

Assume Erdős problem 679 in the simultaneous form stated as Conjecture 4 in Lau's paper. Fix ε=1. There is k₀ and there are infinitely many n for which, simultaneously for k₀≤k<n,
\[
 \omega(n-k)\le 2\log k/\log\log k,\qquad
 \Omega(n-k)\le(2/\log 2)\log k.
\]
Here ω counts distinct prime factors and Ω counts them with multiplicity. Both inequalities must apply to the same n and k. [Lau, Section 1, Conjecture 4](https://arxiv.org/html/2604.15042v3)

For m>1 with r=ω(m) prime factors of positive exponents aᵢ and S=Ω(m), AM–GM gives
\[
 \log\tau(m)=\sum_{i\le r}\log(1+a_i)\le r\log(1+S/r).
\]
The right-hand side is increasing in r and S for positive r,S. For r this follows from log(1+y)≥y/(1+y), applied to y=S/r. Write t=log log k. Substitution yields
\[
 \log\tau(n-k)\le\frac{2\log k}{t}\log(1+t/\log2)=o(\log k)
\]
uniformly in the specified n. The case n−k=1 has τ=1 directly. Consequently for each η>0 there exists an absolute K=K(η,k₀) such that infinitely many n satisfy τ(n−k)≤k^η for all K≤k<n. In particular, η=1 enforces the actual divisor budget everywhere beyond one fixed finite prefix. The named conjecture gives no primality or divisor guarantees at the missing offsets for those very n. The qualifier on finitely many initial shifts cannot be discarded. Lau's unconditional Theorem 1.3 only yields upper bounds of order log k for both ω and Ω and does not give the o(log k) exponent above.

In the other direction Lau's Conjecture 7 would put some m with ω(m)≥log log m within distance O(log n·√(log log n)) below every large n (apply it at n−1). The lower bound τ(m)≥2^ω(m) guarantees only (log n)^(log 2+o(1)), which is below the allowed distance. The same exponent obstruction appears on optimizing the homogeneous Cramér heuristic over a fixed upper large-deviation threshold ω≥a log log n, a≥1. With density exponent I(a)=a log a−a+1, the model gap exponent is 1+I(a), whereas the guaranteed divisor exponent is a log 2. The difference
\[
 a(1+\log(2/a))-2\le0
\]
has its maximum zero at a=2. This last comparison is an exact calculus observation about the heuristic exponents, not an estimate for actual maximal gaps. Neither direction yields a full endpoint or a universal exclusion. [Lau, Section 7](https://arxiv.org/html/2604.15042v3)
