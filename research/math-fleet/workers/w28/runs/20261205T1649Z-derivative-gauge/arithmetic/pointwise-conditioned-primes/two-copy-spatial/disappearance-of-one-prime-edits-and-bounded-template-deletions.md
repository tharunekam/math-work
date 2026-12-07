# Uniform disappearance of a single arbitrary prime edit and of bounded deletions near a finite tangent

Use the actual ordinary Euler law and notation of the companion two-mask paper. The prime prefix m contains all selected primes through Y=1/h; H=log Y and Q_h is the law conditioned on R in J_h=x+hI, where x has finite positive ordinary derivative. Write a squarefree S for any template supported on primes <=Y. Then, uniformly in S,

    Q_h(the actual prefix m differs from S in at most one bit) ->0,               (1)
    Q_h(m is obtained from S by deleting at most k primes) ->0                   (2)

for each fixed k, regardless of the sizes of the edited primes. In particular, independent conditioned prefixes differ in at least four prime bits with probability tending to one.

## A single arbitrary change

The posterior tail estimate in the companion paper shows that for a fixed M sufficiently large, |R_m-x|<=M h except on an event of Q_h probability o(1); for example any M exceeding sup_{z in I}|z|+1 works. Also the largest individual Q_h prefix probability is o(1), by diffuse spatial convergence. Only count candidate edits whose prefix ratio lies in this enlarged window. Write s=R_S and V(Y)=product_{p<=Y}(1-1/p), so the ordinary prefix probability of S is W=V(Y)/phi(S). Mertens gives V(Y) asymptotic to e^(-gamma)/H.

When adding one p to S the candidate ratio is s(1-1/p); when deleting a prime p of S it is s/(1-1/p). For either operation all candidate primes for the same template lie, if any exist, in a single range cP<=p<=CP with P between a fixed positive constant and Y, up to fixed factors. Indeed s>=x/3 for any candidate at small h. If |s-x|>2Mh the displayed relations force p comparable to 1/|s-x|, and otherwise they force p comparable to Y since p<=Y. Take P=min(Y,1/|s-x|), with P=Y at equality s=x. The derivative in p of each candidate-ratio function has magnitude comparable to 1/P^2 throughout the candidate range. Therefore its candidate primes for one operation occupy an interval of length O(hP^2), with one point also allowed. These constants depend only on x,M. If P or hP^2 stays bounded there are boundedly many labels, giving total Q_h mass o(1).

For additions with D=hP^2 tending to infinity, the number of possible primes is O(D/log D) by the Brun–Titchmarsh inequality at modulus 1, after enlarging the candidate interval by a fixed constant and a constant factor. See H. Montgomery and R. Vaughan, The large sieve, Mathematika 20 (1973), 119–134, Theorem 2. The ordinary probability W of the template prefix satisfies W<<1/P. In fact given that prefix the independent remaining Euler loss has mean O(h/H) and therefore has probability at least 1/2 of being <=1/P, for small h and P<=Y. We also have |s-x|=O(1/P). Finite upper density gives mu([x-C/P,x+C/P])=O(1/P) as P grows. Each added label has ordinary prefix probability W/(p-1). Summing the candidate labels gives O((1/P)(D/log D)/P)=O(h/log D). Divide by mu(J_h)~d|I|h.

For deletions let n be the number of candidate primes. If n<=2, the diffuse maximum-atom estimate suffices. Otherwise phi(S)>=product_{candidate p}(p-1)>=(cP)^n for a constant c>0 and P large. The ordinary probability of all candidate outputs is

    W sum_{candidate p}(p-1) << n P/[H(cP)^n] << 1/(H P^2),

uniformly for n>=3 and large P. If D tends to infinity this is o(h). The no-change label is one atom. For uniformity in (1), any sequence of templates either has a subsequence of bounded D or a subsequence D tending to infinity. The preceding bounds force the claimed vanishing on both alternatives.

## Any bounded number of deletions

For (2), fix k>=1. If S>Y^(k+2), then m>=S/Y^k for all outputs of at most k deletions. For prefixes in the enlarged spatial window, R_m>=x/2 gives phi(m)>=xm/2. At most O_k((1+log S)^k) choices occur. Thus their total ordinary prefix probability is

    <<_k Y^k (1+log S)^k/(H S)=o(h)

uniformly on S>Y^(k+2), by eventual monotonicity of (1+log S)^k/S. If S<=Y^(k+2), it has at most 3k(k+2) prime divisors greater than Y^(1/(3k)). Freeze which of these finitely many primes are deleted. Every remaining permitted deletion set has product <=Y^(1/3), so the resulting labels lie in a weighted template ball of radius smaller than sqrt(Y). The uniform spatial packing theorem (companion paper) gives Q_h mass o(1) for each of the boundedly many choices. This proves (2).

## Distances between two independent samples

For a probability law Q on a finite Hamming cube write B_j(y) for a radius-j ball about y, let b_j=Q tensor Q{dist(Y_1,Y_2)<=j} and let u_j=sup_y Q(B_j(y)). Suppose y,z have distance D. Their radius-j balls are disjoint for D>2j; otherwise their intersection is covered by at most 2^(2j) balls of radius j-ceil(D/2). Indeed fix all coordinates where y,z differ; there are <=2^D assignments. On each assignment, outside those coordinates both centers agree, and at least one of their two used distances inside those coordinates is >=ceil(D/2).

By Cauchy–Schwarz b_j^2<=E[Q(B_j(Y_1))^2]=E[Q(B_j(Y_1) intersect B_j(Y_2))]. For j=2, split off D=0, of probability <=u_0. For every D>=1 the cover uses radius at most one. Hence b_2^2<=u_0+16 u_1. For j=3, split off D<=2, of probability b_2. All other intersections are covered by <=64 balls of radius at most one. Hence b_3^2<=b_2+64 u_1. Applying (1) proves b_3=o(1). If Q_h is restricted to any further event of probability bounded away from zero, its radius-one bounds and the same conclusion persist.

The conclusions concern actual localized measures. They leave open clouds where each mask modifies several unconstrained, mutually different prime labels. The first-derivative assertion is still open.
