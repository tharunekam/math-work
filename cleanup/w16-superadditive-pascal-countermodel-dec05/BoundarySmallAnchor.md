# Small-anchor multiplicity transfer at the conference boundary

Independent W16 support, extending BoundaryAveragedAgreement.md and BoundaryTraceProjection.md at 61bd9ecf7f449090da6e01a70013096b6a7ce5a4. This is written mathematics for genuine finite graphs, not a solution of Erdős 77. The clique double count is classical; the new contribution to this checkpoint is its combination with the averaged trace variance. Unlike the previous transfer, the trace dimension is t, not R(t,t).

## 1. Finite transfer

Let n>=4, 2<=t<=n-2, K=R(t,t)<=n, d=2^t, and let G be any eligible vertex set of cardinality g. Let U be an upper bound on the common same-color exterior neighborhood of every monochromatic t-clique (in the full graph, so also in G). For each t-subset P let x_a count vertices in G minus P with trace a on P, m=sum x_a, and V(P)=d sum x_a^2-m^2. V(P)>=0. Put D=max(0,g-t-d U). Let M=choose(n,t), B the number of monochromatic t-subsets, and p=B/M.

If P is monochromatic, its common same-color cell c<=U. The earlier sharp projection inequality, now with all t coordinates, gives (d c-m)^2<=(d-1)V(P). Since m>=g-t, if D>0 then m-d c>=D; if D=0 the inequality D^2<=(d-1)V(P) holds by nonnegativity. Sum over the B monochromatic sets, then enlarge the sum to all t-subsets:

    p D^2 <= (d-1) E[V(P)].                              (1)

The exact Ramsey multiplicity double count uses pairs (P,S) with P monochromatic, |P|=t, |S|=K, P subset S. Every K-set has at least one such P by definition of R(t,t). Every P occurs in choose(n-t,K-t) such S. Hence B choose(n-t,K-t)>=choose(n,K), which after the binomial identity yields

    B choose(K,t)>=choose(n,t), i.e. p>=1/choose(K,t).

Writing C=choose(K,t), (1) gives the finite unconditional transfer

    D^2 <= C (d-1) E[V(P)].                              (2)

It holds for arbitrary G and does not require the conference hypothesis. In an actual red-K_r / blue-K_r avoider, t<r, set U=R(r-t,r)-1 by the same-color common-neighborhood argument. No assumption of random monochromatic anchors is made.

## 2. Averaged conference variance

Suppose every same-color edge codegree is at most T, s=4T+5-n>=0, and e=t^2 s/n<=1/16. Take exactly the good rows from BoundaryAveragedAgreement.md with k=t, so n-g<=(64/3)t^2 s and

    E[V(P)] <= (d-1)n+30t^2 s n.

Insert in (2). This proves the explicit necessary bound

    n <= t + (64/3)t^2 s + d U
         + sqrt(C (d-1) ((d-1)n+30t^2 s n)).              (3)

In particular along sequences of genuine avoiders with t<r and K<=n, it suffices that

    C 2^(2t)/n ->0,       C 2^t t^2 s/n ->0              (4)

to obtain n <= (1+o(1)) 2^t (R(r-t,r)-1). The hypotheses imply e->0 and t=o(n), so the preceding finite assumptions hold eventually. At exact conference saturation s=0 the error bound can instead use the exact earlier E[V] or its upper bound (d-1)(n-t).

## 3. Larger growing pin scale

The classical Pascal bound K<=choose(2t-2,t-1)<=2^(2t-2) gives C<=K^t<=2^(2t^2-2t). Thus the first term in (4) is bounded above by 2^(2t^2)/n. For s=0, any t=floor(c sqrt(log_2 n)) with 0<c<1/sqrt(2) meets (4) eventually, provided t<r. If 0<=s<=n^(1-epsilon) for a fixed 0<epsilon<=1, any 0<c<sqrt(epsilon/2) suffices for both terms because t^2 is logarithmic and the second is bounded by t^2 2^(2t^2-t) n^(-epsilon). Also K<=n eventually. More generally the exact multiplicity p in (1) may improve (4) when a graph-specific lower bound is available.

This grows on the square-root logarithmic scale without the old sufficient restriction 2^(R(t,t)+t)/n->0. The earlier transfer remains useful at small t or when C is large. No claim is made that general Ramsey-critical graphs satisfy the near-conference slack assumption, or that this implies either parent limit.

## 4. Reproducibility and verification scope

check_small_anchor.js checks every labeled graph of orders 4 through 6 and Paley graphs of six prime orders with zero, one or two terminal vertices deleted (n>=4). It tests full and signed-degree-trimmed eligible families, exact variance, monochromatic double-count coverage, deficit transfer and the prior averaged bound when its numerical hypotheses hold. K=2,6,18 for t=2,3,4 are the corresponding classical Ramsey thresholds. U is the actual maximum same-color t-clique codegree. The two identical executions use exact integer arithmetic within the safe range for these orders; they are consistency tests, not a general proof. SmallAnchor.lean formalizes only the abstract finite sum and cover transfer, not the graph-specific double count, analytic theorem, or registered root. Native check pending. Existing primary branches and signed routes unchanged.
