# Critical short-child potential at a set of real centres of Hausdorff dimension one

There is a compact Lebesgue-null set of Hausdorff dimension one in (0,1) such that, for every one of its centres x, the near-critical short successors of selected nested parents alone contribute at least c log log X to the potential sum through height X for all sufficiently large X. The parents A have T_A comparable to A(log A)² log log A. The children obey the square-root prime bound, positive short offsets and adaptive-score obstruction in w28-real-critical-short-parents.md. These x violate the necessary finite-derivative cylinder bound. The signed prime-excess condition is still separate.

Write B(M)=(log M)² log log M. Choose a sufficiently large prime M_0. Put X_j=M_j B(M_j), M_(j+1)=M_j X_j. Fix 0<ε<1/4. A level-j parent A is a squarefree product in [M_j,(1+ε)M_j]. Its permitted next primes P lie in

    J_A=[M_(j+1)/A,(1+ε) M_(j+1)/A].

Thus all possible J_A have length comparable to X_j and lie in a fixed constant multiple range of X_j. Each child AP is again in the required interval. Successive prime choices strictly increase. The sum of all reciprocal tails is small uniformly, so R_A and all limiting ratios are at least 1/2.

## Many good primes at each parent

Put X=X_j, B=B(M_j), Y=exp(log X/log log X), and choose a large absolute D. For each P in J_A let g(P) be the sum of 1/(q−P) over primes q in J_A with DB<q−P≤Y. Then

    average_(P prime in J_A) g(P) ≥ c/log log X.

Indeed the prime number theorem gives N comparable to X/log X in each such interval, uniformly since it has a fixed positive relative length. Partition it into intervals of length at most t. For C B log X≤t≤Y the same-cell count of unordered prime pairs is at least cXt/(log X)² by Cauchy–Schwarz; at most (DB+1)N pairs have separation at most DB. After increasing C, integrate the remaining lower bound against dt/t² and divide by N. Each pair contributes at most the reciprocal of its gap. The integral gives the assertion, as log(Y/(CB log X)) is comparable to log X/log log X.

Every g(P) is at most the full harmonic sum through Y, hence at most 1+log X. At least c X/((log X)² log log X) choices satisfy g(P) ≥ c'/log log X. Keep a subset with pairwise distances at least a fixed integer K by greedy selection, losing at most 2K+1 in cardinality. K is fixed below, independently of j and A.

## Separation, branching and dimension

The limits descending from A lie in I_A=[R_A−C/X_j,R_A]. These intervals can be chosen nested: the first decrement is at most C_1/X_j, all further decrements at most O(1/X_(j+1)), and one takes C>2C_1. Distinct next choices P,P' have ratio centres separated by R_A |P−P'|/(PP')≥cK/X_j². Now X_(j+1)/X_j²=B(M_(j+1))/B(M_j) tends to 4. Choosing K sufficiently large gives sibling intervals separated by at least 1/X_(j+1). All distinct intervals at level j are consequently separated by at least 1/X_j.

Give equal conditional mass to the children of each parent. Each branching count is at least X_j exp(−O(log log X_j)). Since log X_(j+1)=2log X_j+O(1), one has log X_j comparable to 2^j and

    Σ_(i<j) log X_i = log X_j − log X_0 + O(j).

It follows that every level-j cylinder has mass at most exp(O(j²))/X_j. For 1/X_(j+1)≤r≤1/X_j, an interval of length r meets at most 1+r X_(j+1) children at level j+1, by their separation. Its mass is at most r exp(O((j+1)²)). Since log(1/r)≥log X_j grows exponentially in j, this is O_s(r^s) for every s<1. The mass distribution principle gives dimension one. Conversely each branching count is at most C X_j/log X_j by the prime number theorem. Covering by the level-j intervals now bounds the total length by exp(−c j²) for all large j, so the resulting compact set has Lebesgue measure zero.

## Size of the arithmetic contribution

For a branch let x be the limiting Euler ratio. Once P has been selected at A, the subsequent reciprocal tail is O(1/X_(j+1)). Hence Q_A=R_A/(R_A−x)=P+O(X_j²/X_(j+1))=P+O(1), Q_A≤P, T_A comparable to X_j and e_A=A/T_A comparable to 1/B. Thus x is irrational: e_A>0 tends to zero. For each q counted in g(P), the exact identity e_(Aq)=e_A(q−Q_A) gives e_(Aq) comparable to (q−P)/B and at least 1 when D is sufficiently large. The logarithm of T_(Aq)=Aq/e_(Aq) is (2+o(1))log A, uniformly over these q. In its dyad H<T_(Aq)≤2H, the label m=Aq satisfies H≤m≤H exp(O(log H/log log H)), and q=H^(1/2+o(1)). The offsets are below T_A^(4/7) and above every fixed multiple of 1/(e_A log(4AT_A)) eventually.

Each such label contributes U_(Aq) at least c B/((q−P)(log A)²). Our chosen P therefore yields at least c B/((log A)² log log X_j)≥c' per generation. All labels from different generations are distinct. Their heights in generation j are at most C X_j², with log X_j comparable to 2^j. At least c'' log log X entire generations lie below height X when X is sufficiently large. This proves the pointwise lower bound uniform over the constructed set. The selected parents have T_A/(A log A) tending to infinity, so none of these centres has finite ordinary derivative under the cylinder condition.
