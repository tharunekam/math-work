# Partial two-hit certificates: critical direction entropy and deletion-robust matching

Written proof (not Lean/stock acceptance). This improves the critical sparse-direction result in DirectionEntropy.md and makes its expansion parameter genuinely strong: |U| >= q|E|, rather than |E| <= b|U| for b >= 1. No unrestricted dense-family exponent or priority claim.

## 1. Finite partial-certificate lemma

Let g rows each contain k distinct sites, k>=6, and let their union have size s<qg, with positive integer quota q. There is a set T of at most floor(12qg/k) sites meeting at least ceil(g/2) rows in at least two sites each.

Sample each occupied site independently with probability 6/k. Write B for the number of rows with fewer than two hits. Then
    E|T|=6s/k,
    E B=g[(1-6/k)^k+6(1-6/k)^(k-1)].
For k>=6 the latter bracket is <=7 exp(-5)<1/4 (for k=6 it is zero). Hence the expected integer cost k|T|+24qB is <12qg. Some sample realizes a cost strictly less than 12qg, implying the two asserted bounds. This is also deterministic by conditional expectations of that same cost; no augmentation for the missed rows is needed. It avoids the log k loss from requiring two hits in every row.

## 2. Exact direction-entropy theorem

Let S be N distinct positive directions in (P,2P], P integer, 2(k-1)<P. Choose a uniformly random G-subset D of S, 1<=G<=N. Put Q=4P(k-1)+1 and
    J=max_{1<=z<=2P(k-1)} #{d in S: z=a*d, 1<=a<k}.
For primes J=1; for integers J<=k-1 and J<=max tau(z).
Define
    g0=max(floor(k/q)+1, floor(k(k-1)/(J*q^2))+1),
    h0=ceil(g0/2), h1=ceil(G/2),
    t_h=min(Q,floor(24q h/k)).
Then the probability that ANY subfamily E of D admits ANY integer placements with |U|<q|E| is at most
    sum_{h=h0}^{h1} binom(Q,t_h) binom(J*binom(t_h,2),h) (G)_h/(N)_h.       (1)
If g0>G the probability is zero. Falling factorials and binomial coefficients have their usual zero conventions.

Proof. A violating g-row family has s>=k, so g>k/q. Each unordered pair of occupied sites belongs to at most J rows by its positive difference, giving g*k*(k-1)<=J*s*(s-1)<J*q^2*g^2. Thus g>=g0. By the lemma choose h=ceil(g/2) covered rows and a sample of size <=floor(12qg/k)<=floor(24qh/k). Reduce the sample modulo Q. Two hits in a row differ by at most 2P(k-1)=(Q-1)/2, so they survive distinctly and their unsigned difference is exactly the smaller circular separation. Therefore each of the h covered directions belongs to the candidate set of bounded factorizations of residue pairs. Pad to t_h residues; at most J*binom(t_h,2) labels can occur. For each padded support and each h-subset of its candidates, the chance it lies in D equals (G)_h/(N)_h. Union bound proves (1). No common window or assumptions on phases, signs or sizes of starts are used. Folding is only applied to the certificate, not to the entire deficient configuration.

## 3. Consequences

Set c=24q/k, assume c<=1 and cG<=Q. Put
    B=(eQ/(cG))^c * e J c^2 G^2/(2N).
Then (1) is at most B^h0/(1-B) when B<1. Indeed the standard binomial bound and monotonicity of x log(eQ/x) for 0<x<=Q give per-h factor <= (eQ/(ch))^c * e J c^2 hG/(2N). This increases with h because 1-c>=0, hence is <=B. Terms with t_h<2 or insufficient candidates vanish. Use g0>G separately.

* Critical G=floor(sqrt(P)), q=1, prime pool or full integer pool. For sufficiently large P take k=ceil(100 log P/log log P). Then c=(24/100+o(1)) log log P/log P, Q~4Pk and log(eQ/(cG))=(1/2+o(1)) log P. Thus (eQ/(cG))^c=(log P)^(0.12+o(1)). In the prime case J=1 and N asymp P/log P; in the integer case J<=k-1 and N=P. In both cases J c^2 G^2/N <=(log P)^(-1+o(1)). So B<=(log P)^(-0.88+o(1)), and the failure probability is at most exp(-Omega(log P)) in the integer case (h0>=k/2), and exp(-Omega(log^2 P/log log P)) in the prime case (h0>=k(k-1)/2). This improves the previous log^2 P sufficient length at critical density. In the integer case the same proof with the constant 100 increased makes the failure smaller than any prescribed inverse power of P.

* Prime pool, fixed 1/2<theta<1, G=floor(P^theta), q=1. Take k=ceil(C G/sqrt(N)) with sufficiently large absolute C, e.g. 100. Then k grows as a positive power of P, so the entropy factor tends to one, and e J c^2 G^2/(2N)<=288e/C^2<1/4 for C=100. Hence B<1/2 eventually. The sufficient length is O(P^(theta-1/2)*sqrt(log P)), removing the arbitrary positive exponent slack of the previous statement. Failure <=2^(1-h0), with h0>=k(k-1)/2. If g0>G, there is no possible violation even before this probabilistic estimate. This beats the written generic cube-root family-size exponent for theta<3/4.

* Strong expansion and deletion robustness. For fixed theta<1/2 and G=floor(P^theta), choose an integer R large enough that c<=24/R<min(1,(1-2theta)/(2(1-theta))). Let k be any fixed integer >=R, q=floor(k/R). Then c<=24/R, J<=k-1 is fixed, Q=O_k(P), and B=P^{2theta-1+(1-theta)c+o(1)} tends to zero. Thus with high probability every placed subfamily has >=q times as many sites as rows. Hall applied to q clones of each row gives q pairwise distinct representatives per direction, all mutually distinct. Even after deleting any q-1 sites per row, every subfamily's surviving union loses at most (q-1)|E| sites, so ordinary Hall still holds. No random phases. For fixed theta>1/2 in a prime pool, the same strong conclusion holds when k>=100 q G/sqrt(N), with k<P/2, provided the entropy factor tends to one (e.g. q fixed or growing subject to that range). This is a genuine stronger expansion parameter, unlike the previous b>=1 inequality which permits more rows than sites.

These statements are simultaneous over all independent starts, including signed ones. They imply the corresponding common-window result at width 2Pk. For sufficiently large cyclic moduli the existing FiniteModulus.md gap cut transfers the assertion, with the same quota: a violation has s<qG and a modulus >2P*qG suffices. Neither partitioning the full pool into random sparse families nor the quota estimate removes the dense-family obstruction at k below n^(1/3). In particular there is no solution to the unrestricted modular child or cash root.

External input for the prime asymptotic is only the usual two-sided dyadic prime-count estimate. The finite audit checks conditional expectation, circular decoding and candidate-count bounds; it is not a proof assistant verdict.
