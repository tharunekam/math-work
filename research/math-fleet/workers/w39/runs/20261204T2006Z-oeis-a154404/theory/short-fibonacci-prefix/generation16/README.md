# Simultaneous central Catalan valuations with disjoint prime summands

Generation 16, 2026-12-06. Written deduction from the uniform bounds of [generation 15](../generation15/README.md) and the previously kernel-verified global shift multiplicity two. No new prime-pair conjecture or independence assumption.

## Statement

Write L=log X, u=log L, T=max{t:C_t<=X}, m=floor(log_2(T+1)). Fix D>0 and take all integer weights w with |w-m/2|<=D sqrt(m). Use the complete strata A_w={1<=t<=T:popcount(t+1)=w}; their distinct Catalan valuations are w-1. Uniformly for integers 4<=K<=u and either target parity, at least c_D XK/u integers n in [X/2,X] have at least c_D sqrt(u) such valuations each admitting at least c_D sqrt(u) distinct odd prime summands p in n=p+F_s+C_t with 2<=s<=K and t in that stratum. Moreover, the prime sets for these valuations can be chosen pairwise disjoint. Thus the same targets have at least c'_D u distinct prime summands collectively. Constants may be reduced in the conclusions.

More generally, for any nonempty selection of B' complete central strata, at least c_D XK/u targets have at least c_D B' good strata with the same disjoint per-stratum multiplicity bound. In particular K comparable to u yields a positive fraction of each parity, not a universal positivity theorem.

## Proof

By generation 15 section 1, each J_w=|A_w| is comparable to L/sqrt(u) uniformly, and the number B of central weights is comparable to sqrt(u). Let r_w(n) count distinct prime summands in the rectangle for stratum w on the chosen parity in the dyadic interval. The first and second moment estimates in generation 15 section 2 imply

    M_w=sum_n r_w(n) >= a_D XK/sqrt(u),
    sum_n r_w(n)^2 <= b_D XK.

Take a sufficiently large fixed A (depending only on D), log Q=c0 u/A, and U the union of the F_s translates of the integers in [1,X] coprime to the product of the odd primes <=Q, restricted to [1,X]. The normalized exceptional-row bound of generation 15 is uniform in w, and the same rough-translates set U works for every w. Its Brun--Titchmarsh and Mertens estimates give simultaneously

    sum_{n outside U} r_w(n) <= M_w/4,
    |U| <= b'_D XK/u.

With tau=a_D sqrt(u)/(4 b'_D), targets in U with r_w(n)<tau contribute at most M_w/4. Consequently the set H_w of targets of the chosen parity in U intersect [X/2,X] with r_w(n)>=tau has mass at least M_w/2. Cauchy--Schwarz gives |H_w|>=a'_D XK/u.

For a chosen nonempty set of B' strata put h(n)=#{w:n in H_w}. Sum over U: sum h(n)>=a'_D B' XK/u, with 0<=h<=B'. Put delta=min(1/2,a'_D/(2 b'_D)). Targets with h<delta B' contribute at most (a'_D/2) B' XK/u. Therefore at least (a'_D/2) XK/u targets satisfy h>=delta B'. For all central weights this is Omega_D(sqrt(u)) good strata. This uses concentration on the COMMON rough-translates set, not independent stratum events.

## Disjoint allocation

For fixed n, each prime p can appear in at most two strata: the same shift n-p has at most two registered Fibonacci--Catalan indexed pairs by the global multiplicity-two kernel theorem (run 47455448417, artifact 15903433921, recorded in worker STATE). Let the good strata be vertices. Assign primes appearing only once directly to their stratum; for each prime appearing twice draw an edge of a multigraph between the incident strata. Add a dummy vertex joined once to every odd-degree vertex. All degrees are now even, including the dummy by the handshake lemma. Orient each Euler circuit cyclically and allocate each real edge's prime to its head. Removing the dummy edges leaves indegree at least floor(d/2) at a vertex of original shared degree d. A stratum with b single primes thus receives at least b+floor(d/2)>=floor((b+d)/2), at least floor(tau/2). Every assigned prime is valid and occurs in only one allocated set. This proves the conclusion.

## Limits and verification

The simultaneous central-stratum result strengthens the generation 14 aggregate lower multiplicity and the generation 15 individual-stratum result. The new step is counting good strata on their common small support and balancing their prime incidence; the analytic inputs and attribution remain those of the earlier notes. The finite regression checks allocation for all simple graphs up to six vertices and 4096 seeded multigraph/single-prime systems. It is not a proof of the analytic estimates. The written deduction has not been independently reviewed or Lean-checked. It does not close the central positive-support threshold gap u/log u versus u and neither proves nor refutes the full registered conjecture.
