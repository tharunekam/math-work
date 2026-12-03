# E1013 R2.H2: quantitative sparse-jump theorem and limitation of global envelopes

Read-only complementary research for default owner w02; w10 has a worker-only lease, not an exact-target lease. The registered target is `Erdos1013.erdos_1013.parts.ii.R2.H2`, reduction blob e7be8de4faaf2eb62839ea36be8fc5ea1207e753 at source pin 972e6293d9f0bbfcbc8930a91220e0a2021f8958. The literal target requires, for every positive natural m, eventually m*h(k+1) <= (m+1)*h(k), where h=h3. This note does not prove that target. Current main 099ae122fa4a4055418e03952e297907267d30a4 was freshly compared by root-tree entries: proofs, reductions, statements and tools trees match the source pin. Its exact H2 proof file is absent from the proof tree; this does not establish public availability or eliminate pending PRs. No competing target claim is made.

Credit the existing repository proofs of the lower and upper variants, Git blobs 7f10c139de902c1917429a3e2fbb579fc330a37e and c0d1ef40c0f4391ee10e03573f151925cc5a6431 respectively, and the existing R2.H1 proof, blob 37eb99e44530cb498595f9499bad56b0913eef81. Their mathematical conclusions are used as prior results, not rechecked or recredited here. For every epsilon>0, eventually (1/2-epsilon)*g(k) <= h(k) <= (2+epsilon)*g(k), g(x)=x^2 log(x). Also h(k)>0 and h(k) is nondecreasing for k>=1. The source of the earlier full-neighborhood doubling bound is the integrated color-cover research, blob 1c39674849d980a08fd7793865d8e35e3412d9a1; no new audit of the 79 existing helpers is claimed.

## 1. Finite window budget

For a nondecreasing real sequence a and natural s,n,l, put D_i=a(s+i+1)-a(s+i)>=0. For a subset J of {0,...,n-1} suppose d <= a(s+i+l)-a(s+i) for i in J. Telescoping a window gives sum_{t=0}^{l-1} D_{i+t}; hence summing over J and enlarging to all n windows gives

    d |J| <= sum_{i=0}^{n-1} sum_{t=0}^{l-1} D_{i+t}
           <= l sum_{j=0}^{n+l-1} D_j
           = l (a(s+n+l)-a(s)).

Each increment occurs at most l times, and all omitted terms are nonnegative. Empty J, n=0 and l=0 are included. No positivity of d is required for this displayed inequality. The companion uncompiled Lean file proves the same inequality using induction on l and telescoping the n increments for each added offset; it does not claim an exact registered statement.

## 2. Apply to the already proved order bounds

Fix q>1 and integer N>=2. Let B_q(N,T,L) be the number of indices N<=k<N+T with h(k+L)>=q*h(k). Set a(j)=log h(j) on j>=1 (extend at j=0 by a(1)). Positivity, monotonicity, and the logarithm's product identity give d=log q>0 for every such window. Therefore

    B_q(N,T,L)*log q <= L log(h(N+T+L)/h(N)).

If T=N and L=L(N)>=1 is o(N), the two global order bounds imply limsup h(2N+L)/h(N) <= 16: for epsilon in (0,1/2) take the quotient of the respective bounds, use (2N+L)/N -> 2 and log(2N+L)/log N -> 1, then let epsilon decrease to zero. Thus limsup B_q(N,N,L)/L <= log(16)/log(q). If instead T=T(N)=o(N) and L=o(N), the same calculation yields log(4)/log(q). These are bounds on the number of starts, not claims that overlapping windows are independent.

For L=1 and q=1+1/m with m a positive integer, the number of literal H2 failures (strict ratio >q) in [N,2N) is eventually at most C_m=floor(log(16)/log(q)); the integer bound follows because C_m+1 exceeds the limiting upper bound, including when that upper bound is an integer. In any sublinear-length interval [N,N+T(N)) the analogous eventual bound is floor(log(4)/log(q)). Summing dyadic intervals gives O_m(log X) failures up to X. More strongly, for every real p>0 the sum over literal bad k of k^(-p) converges: for dyadic blocks [2^j,2^(j+1)), the tail contribution is at most C_m*2^(-jp), a convergent geometric series. This is stronger than natural density zero. For 0<delta<1, windows with length floor(k^delta) fit within a window of length L_j=ceil(2^((j+1)*delta)) on the jth dyadic block, by monotonicity. The long-window bound gives O_q(2^(j*delta)) bad starts per block and O_q(X^delta) up to X. Their k^(-p) sum converges whenever p>delta. No new global graph existence theorem is needed.

## 3. Explicit abstract obstruction to finishing H2 from these premises

Even the global order envelopes, positive strict integer monotonicity and eventual Mycielski doubling do not imply the exact eventual ratio claim. For integers k>=1 set j(k)=floor(log_2 k) (equivalently 2^j<=k<2^(j+1)), g(x)=x^2 log x and

    A(k)=k+floor(max(g(k),(3/2)g(2^j(k)))).

Both functions inside the maximum are nondecreasing, so A(k+1)>=A(k)+1 and A(k)>=k. Since g(2^j)<=g(k), g(k)+k-1<=A(k)<=1.5g(k)+k. These inequalities imply both known asymptotic envelopes and eventual A(k+1)<=2A(k)+1, since the upper-to-lower quotient tends to 1.5<2. For k=2^j-1, the previous plateau value 1.5g(2^(j-1)) divided by g(2^j-1) tends to 3/8, so for all large j the maximum is just g(k). For k=2^j the maximum is 1.5g(k). The additive k and floor error are negligible relative to g(k). Thus A(2^j)/A(2^j-1) tends to 3/2, so m=3 (threshold 4/3) has infinitely many strict failures. The construction is not claimed to equal the graph minimum h or satisfy additional graph-specific constraints. It is a countermodel to the proposed purely global-envelope inference and not a refutation of the catalogue statement.

## 4. Validation and restart

Ordinary argument complete at the stated partial scope. `WindowJumpBudget.lean` is a new uncompiled generic helper; no Lean/Lake executable was found and no separate independent-review agent was exposed. Exact-target development and publication require the full coordinator, which could not be transferred into the shell (raw.githubusercontent.com DNS resolution failed); the worker-only portable coordinator cannot take a target. No registered target was solved. The concrete restart condition for H2 is a graph-specific restriction excluding infinitely many isolated jumps (or a direct local chromatic extension bound with o(h(k)) extra vertices); existing order bounds and doubling alone cannot do so. Do not repeat the prior E472 fallback absent a new adaptive prime lower-bound route. No new schedules or proof PRs.
