# A two-residue upper sieve for shifted common divisors on subpower intervals

The pointwise interval theorem below applies whenever log W/(1+log log(3A)) tends to infinity, with neither a rank cap nor a positive-power assumption on W. Here W is the interval length and A is the squarefree parent. For instance on log A≤(log s)² it applies to every W with log W/log log s tending to infinity, including W=exp((log log s)²). The earlier W28 note long-interval-shifted-gcd.md already proved the full local-law upper for positive-power intervals when ω(A)≤3 log s/log log s, extended it to log W much larger than log s/log log s under the same rank cap, and discarded other ranks in aggregate. It also proved the long-interval asymptotic. In particular the aggregated positive-power law and its coprime factor x below were already available. The advances here are the pointwise two-residue sieve at the smaller subpower scale without the rank assumption, and explicit accounting in the matched-complement comparison.

Fix real 0<x<1 at a hypothetical finite positive derivative of the ordinary Euler-ratio distribution. In the registered W28 comparison an ordered edge goes from squarefree A to Ap, R_A=φ(A)/A=x+1/s, Q_A=1+xs, w=p−Q_A and T_(Ap)=sp/w. The actual prime p>P⁺(A) has terminal cutoff T_(Ap)≤X. The real model has parent s≤X, P⁺(A)≤Q_A+s, w≥η_A and no terminal clipping. Fix 0<γ<θ≤4/7 and the band s^γ≤w≤s^θ. For the limiting 17/30 short comparison take θ≤17/30. Let dJ_A be the full band measure V_0(Ap)f(h_(Ap))dp/log p, for positive Lipschitz f comparable to 1+h, including the original U test. S_U denotes the registered eligible pool.

Independently retain each prime ℓ|A with probability 1/(ℓ−1), producing the random set L_A (2 is certain when present). Choose ANY function b_A from subsets of the prime divisors of A into [0,1], allowed to depend on A and X. Weight the actual band by b_A of the set of common prime divisors of A and p−1. Then

    D_(band,b)(X) ≤ Σ_A E b_A(L_A) ∫_band [2 log s/log w] dJ_A + o(S_U(X)).     (1)

The error is uniform over the functions. Apply separately on any fixed finite partition of the exponent range to allow different events on different cells. For the coprime event the coefficient multiplying the full local band before 2 log s/log w is

    B_A=∏_(ℓ|A)(ℓ−2)/(ℓ−1) ≤ R_A=x+1/s.                                 (2)

Forbidding only primes outside E restricts the product accordingly, and gives at most R_A / ∏_(ℓ|A,ℓ∈E)(1−1/ℓ). Each excluded odd prime contributes the further factor 1−1/(ℓ−1)^2 relative to its Euler factor. Thus on parents divisible by 3 the full coprime product is at most 3R_A/4. For b_A(S)=v^|S|, 0≤v≤1, the independent average is ∏_(ℓ|A)(1−(1−v)/(ℓ−1))≤R_A^(1−v) since log(ℓ/(ℓ−1))≤1/(ℓ−1). For at most k common primes one may use the exact independent probability or min(1,inf_(0<v≤1) v^(−k)R_A^(1−v)). For 1≤k<λ=−log x the latter is ≤x(eλ/k)^k+o(1).

Retain the subunit family ℱ and exactly its clipped real subintegral in matched-arithmetic-breaks-scalar-successor-barrier.md. If the established comparison for its complement gives D_rest−ρJ_rest≥cS_U, select any parent set C. Its band here is disjoint from ℱ except bounded initial times. Assign its entire real band once, and subtract just its b-weighted true records. The remaining genuine weight satisfies

    (D_rest−D_(band,b,C)) − ρ(J_rest−J_(band,C))
       ≥ cS_U + Σ_(A∈C) ∫_band [ρ−2 E b_A(L_A) log s/log w]dJ_A − o(S_U).    (3)

This leaves the 1−b fraction of the actual records on C's band, alongside actual and real records outside that band. For the coprime class and γ>2x/ρ the improvement is at least (ρ−2x/γ−o(1))J_(band,C). The unchanged explicit ρ=2.12, θ=4/7 admits such a band for every x<106/175; at x=3/4 with 3|A it suffices that γ>1.125/2.12. The full U comparison at 2.12 remains valid after ℱ removal by its established matching. The existential larger complementary multipliers apply with their respective weight.

For C all parents, J_band is comparable to S_U. At a derivative candidate s≪_x A log(2A) bounds η_A uniformly by the registered cutoff formula. Every large eligible parent P⁺(A)≤s belongs to the enlarged model. In u=log s/log(sp/w) the exact raw relative density is (log s/log p)(p/Q_A)du. Its fixed-power endpoints tend to 1/(2−γ) and 1/(2−θ), and h_(Ap)=u(h_A+log p/log s). Thus every such parent supplies a fixed positive fraction of V_0(A)(1+h_A). The upper bound follows from the established full real short comparison. For a restricted C we retain its J_(band,C) without assuming positive density. Inequality (3) forces actual weight into the remaining union of offsets and divisor patterns. It does not upper-bound subpower offsets or all shared-prime patterns.

## The uniform interval sieve

Let x>0 be fixed and A squarefree with φ(A)/A≥x. Let I have length W tending to infinity and lower endpoint greater than sqrt(W). Write n=log W and assume (1+log log(3A))/n→0. The arithmetic theorem requires neither an Euler time nor a rank cutoff. Uniformly in I, A and b_A in this limit,

    Σ_(p prime in I) b_A({ℓ|A : ℓ|p−1}) ≤ (2W/log W)[E b_A(L_A)+o(1)].       (4)

Discard any p matching a prime divisor ℓ|A larger than H=(2+log(3A))n³. There are at most W Σ_(ℓ|A,ℓ>H)1/ℓ+ω(A)=o(W/n) such integers: the sum is ≤(log(3A))/(H log 2) and ω(A)≤log(3A)/log 2=exp(o(n)). The independent law assigns probability o(1) to any such match. Set P={ℓ|A : ℓ≤H}. Fix k and choose a subset of at most k shared primes in P, with squarefree product d≤H^k=exp(o_k(n)). For the exact configuration impose p≡1 mod d and p not congruent to 1 mod each ℓ in S=P minus the chosen primes. If 2∈S there are no large prime candidates. Otherwise the independent probability among P is

    π_P(d) = 1/φ(d) ∏_(ℓ∈S)(ℓ−2)/(ℓ−1).                                    (5)

Write p=1+dm. Its m interval has length W/d. Sieve up to z=(W/d)^(1/2)/n^4. At primes dividing d there are no forbidden classes. At each ℓ∈S exclude two classes p=0,1 mod ℓ. At the remaining ℓ≤z exclude p=0 only. All of P is below z because log H=o(n), and all candidate primes exceed z for large W. The count in the forbidden classes indexed by squarefree j has main term (W/d)ν(j)/j and error ≤ν(j), with multiplicative ν and ν(ℓ)≤2. The elementary Selberg upper bound is

    N_d ≤ (W/d)/G(z) + O(z² log²(2z)),
    G(z)=Σ_(j≤z) μ²(j)∏_(ℓ|j)ν(ℓ)/(ℓ−ν(ℓ)).                                  (6)

Indeed, omit primes with ν=0 and write a_j=ν(j)/j and g_j=∏ a_ℓ/(1−a_ℓ). The majorizing square with λ_1=1 supported on squarefree j≤z has main quadratic form Σ λ_iλ_j a_[i,j]=Σ Y_l²/g_l, where Y_l=Σ_(l|j) λ_j a_j. Choose Y_l=μ(l)g_l/G(z), giving the claimed main term and λ_1=1 by inversion. Its weights satisfy |λ_j|=(g_j/a_j)G_(j)(z/j)/G(z)≤1: multiply all terms in the coprime-to-j sum G_(j)(z/j) by every divisor of j. The aggregate remainder is ≤(Σ_(j≤z)2^ω(j))²≪z² log²(2z), by summing the divisor function.

For the one-class kernel G_0(y)=Σ_(m≤y)μ²(m)/φ(m)=log y+O(1). Convolve 1/m with the multiplicative coefficients of local polynomial 1+(X−X²)/[ℓ(ℓ−1)]. These coefficients have finite absolute sum with weight 1+log m and signed sum 1, proving the estimate by harmonic summation. Excluding all ℓ|q for squarefree q gives G_(0,(q))(y)≥(φ(q)/q)G_0(y), by partitioning the unrestricted sum according to the common part with q.

Expand the two-class factor 2/(ℓ−2) around 1/(ℓ−1) for ℓ∈S. Its positive extra is ℓ/[(ℓ−2)(ℓ−1)]. For the product e of chosen extra primes the remaining one-class sum excludes de. Hence

    G(z) ≥ [φ(d)/d] Σ_(e|∏S,e≤z) [∏_(ℓ|e)1/(ℓ−2)] [log(z/e)+O(1)]
         ≥ [φ(d)/d] ∏_(ℓ∈S)(ℓ−1)/(ℓ−2) [log z−O(1+log log(3A))].             (7)

Under normalized product weights ℓ belongs to e independently with probability 1/(ℓ−1). The expectation Σ_(ℓ∈S)log ℓ/(ℓ−1) of log e is O(1+log log(3A)): up to max(3,log(3A)) use the first Mertens estimate, and above it use Σ_(ℓ|A)log ℓ≤log A. Finally E[(log z−log e)_+]≥log z−E log e. This handles large full primorials without imposing them as moduli.

From log z=(log W)/2+O_k(log H+log n)=(1/2+o_k(1))log W and log log(3A)=o(n),

    N_d ≤ (2W/log W)(1+o_k(1)) π_P(d) + O((W/d)n^(−6)).                     (8)

On summing remainders use Σ_(d|A)1/d≤1/R_A≤1/x. For the tail with ≥k shared primes require just p≡1 mod d for each k-fold d. Equations (6)–(7) with S empty give (8) with 1/φ(d) in place of π_P(d). The resulting normalized tail is at most (1+o_k(1))[2 log(1/x)]^k/k!+o_k(1), by Σ_(ℓ|A)1/(ℓ−1)≤2Σ_(ℓ|A)1/ℓ≤2 log(1/x). The independent tail has the same factorial bound. Sum (8) against the prescribed [0,1] weights below rank k, bound the other weights by the tail and let k tend to infinity. This proves (4). For each fixed k all o_k(1) terms tend to zero uniformly as n→∞ and (1+log log(3A))/n→0; the rank tail is uniform by fixed x. In particular the result applies to intervals centered anywhere among the positive-power bins used above, as well as to subpower lengths outside the earlier rank-capped result. For these shorter lengths (4) compares to W/log W; it supplies no constant multiple of W/log s when log W=o(log s).

## Weights, heights and horizons

Partition the entire band into equal logarithmic w intervals of ratio between (1+ε)^(1/2) and 1+ε; this is possible for large s and removes a small last-interval problem. On each such bin log W=log w+O_ε(1). When log A≤(log s)², the hypothesis of (4) holds uniformly on this positive-power band. Exactly V_0(Ap)=s/[Aw log²(sp/w)] and h_(Ap)=log(Ap)/log(sp/w). Across a bin the former varies by relative O(ε) and 1+h_(Ap) by relative O_x(ε/log s); Lipschitz regularity and comparability give the latter estimate for f as well. Sum (4) against these positive weights, with log p=log s+O_x(1), then let ε decrease to zero. This incurs uniform additive o(1) times the full parent band. Dropping ordering and terminal truncation for the upper bound is permissible; the original real band is present above η_A for large s.

The discarded log A>(log s)^2 has absolutely summable actual and real band mass. On Y≤s≤2Y all enlarged parents have P⁺(A)≤5Y. Under normalized squarefree reciprocal weights on these primes, let H'=log A/log(5Y). For fixed L=8, log E exp(LH')≤Σ_(p≤5Y)(exp(L log p/log(5Y))−1)/p≪_L 1 by convexity and the first Mertens bound. The unnormalized total is O(log Y) by Mertens' product estimate. The discarded range has H'>0.9 log Y eventually and (1+H')1_(H'>0.9 log Y)≪Y^(−5)exp(8H'). Thus the dyadic sum of (1+h_A)V_0(A) over it is O(Y^(−3)). Each such parent's real band is O(V_0(A)(1+h_A)), and the same upper bound holds for its actual band by (6) with only the single prime class and d=1 on fixed-ratio intervals. The high-height costs therefore sum to O(1), as do bounded initial times. Since S_U diverges and the full enlarged real band is O(S_U), this proves (1).

The elementary prime estimates used above are in Chapter 8 of R. C. Vaughan's analytic number theory notes, https://personal.science.psu.edu/rcv4/CENT.pdf . The predecessor long-interval-shifted-gcd.md, derivative reductions, full enlarged short bound and matched packet are unpublished W28 research notes in this directory, in particular scalar-height-successor-balance-and-barrier.md and matched-arithmetic-breaks-scalar-successor-barrier.md.
