# Side divisors and two prime factors give the short-cofactor threshold 4/13

Fix a reduced rational a/b in (0,1) which equals no squarefree Euler ratio, and a fixed C>0. Use the ordinary independent marks on primes through H. For a marked Euler ratio c/d in lowest terms let q=P⁺(d), t=d/q. For each fixed θ<4/13 there is η>0 such that

    H Pr(|c/d−a/b|≤C/H, t≤H^θ) ≪ H^(-η).

This uses the dyadic estimates and exact identities of the independent 2/7 audit (blob 41a6ba59bd3cdc5507764a95ec4d664d7bab4d94). The improvement uses an integer factorization after removing two prime factors. All statements are for the finite Euler prefix.

## Dyads with potentially nonnegligible mass

We recall the notation to make the argument reproducible. Write A=at, k=bc−atq, y=at+k, h=gcd(c,q−1), v=(q−1)/h, Y=y/h, j=gcd(c/h,φ(t)), D=φ(t)/j, c₁=c/(hj), G=gcd(c₁,φ(v)), U=φ(v)/G, V=c₁/G, F=DU. On admissible labels k and Y are nonzero. Both t and v are squarefree and coprime, because t|d and Dv divides the coprime squarefree residual label m/d. Thus N=tv is squarefree. The exact relation is

    bV φ(N)=F(aN+Y).

In a dyad let t∼S, |k|∼K, q−1∼X, λ=XS/(HK)≫1, W=X/h, and G∼W/B. Up to subpower factors, the known quarter-power estimates are the sum of H^(-1/2) S² K^(-1/2) λ^(-3/2) (h/S)^(1/2) (j/S) and H^(-1/4) S^(1/2) K^(-1/4) λ^(-5/4) (h/S)^(1/4). The independent upper bound 1/(Bλ) uses bj dividing Av+Y and W≫j (θ<1/3). The latter term of the quarter-power estimate has a strict power saving throughout.

Suppose the theorem fails and select dyads with normalized mass H^(-o(1)) along diverging H. Only (log H)^O(1) dyads are used. Pass to limiting exponents s,κ,ρ,μ, respectively of S,K,S/h,S/j to base H. They are nonnegative. The bounds above force λ,B=H^o(1) and

    1/4≤s≤θ,        (κ+ρ)/2+μ ≤ 2s−1/2.

In what follows h and j in exponent formulas denote actual dyadic sizes. We have U=H^o(1), D≤H^(μ+o(1)), |Y|≤H^(ρ+o(1)), V≤H^(μ+o(1)), by v/φ(v),t/φ(t)≪log log H. Set M=1−s+κ+ρ so N=H^(M+o(1)) and v=H^(M−s+o(1)). The normalized weight of each individual label is at most H^(−w+o(1)), where w=1−2s+2κ+ρ+μ, from H h² jG/(S²X³ log H). In particular μ+ρ≤4s−1<s, and μ+ρ<(1−s)/2; these inequalities hold with a fixed margin at s≤4/13.

## A centered divisor

For each ordered prime prefix e of N, its next prime p is bounded by Δe with Δ=H^(μ+o(1)). Indeed R_e−R_N≪log H/p for R_e=φ(e)/e. If bV R_e≠aF, its distance from aF is at least 1/e, while at most O(bV log H/p)+F|Y|/N. For e≤N/(2F|Y|), absorb the last term. For bigger e, p≤N/e≤2F|Y|≤e since F|Y|≪√N. Equality bV R_e=aF gives Y<0 and p≥aN/|Y|. Then only p remains (N≫Y²), forcing |Y|=aN/p. As p≫t (N/|Y|≫X≫t), p|v, hence N/p≥t, impossible because |Y|=o(t).

The divisors of N therefore have consecutive ratios at most Δ. To see this, initially the product is 1. If the divisors of e approximate each z∈[1,e] from below within a factor Δ, adjoining p≤Δe preserves the property: use old divisors up to e, e in a gap (e,p), and p times an old divisor for z≥p. Symmetry gives an improvement specifically at the center. The nearest divisors on the two sides of √N are E and N/E. Consequently E≥√(N/Δ).

For such an E, the congruence φ(E)|DU(aE l+Y), N=E l, permits at most 1+O(N gcd(DU,φ(E)) gcd(E,Y) log log H/E²) values of l. Sum before E over D≤H^(μ+o(1)), U≤H^o(1): the sum of gcd(DU,φ(E)) is at most Dmax Umax τ(φ(E))². Also Σ_{E≥z}gcd(E,Y)/E²≪τ(|Y|)/z. Hence for each Y there are at most H^(M/2+3μ/2+o(1)) tuples N,D,U. Each N has H^o(1) choices of t. For nonzero Y in a dyad, hY=at+k allows O(1+K/|Y|) choices of h,k, resulting in joint parameter cost H^(max(ρ,κ)+o(1)). All remaining parameters are fixed by these data. The normalized exponent is consequently at most

    −1/2+3s/2−3κ/2−ρ/2+μ/2+max(ρ,κ)
    ≤ −1/2+3s/2−κ/2+(ρ+μ)/2.

Nonnegligible mass requires ρ+μ≥1−3s+κ.

## A divisor containing t, or two remaining large primes

Set Z=1−3s+κ+ρ+μ; thus Z−μ≥1−3θ>0. Fix a sufficiently small positive δ with 3δ<Z and δ<Z−μ. The dyad entries with a divisor z|v satisfying H^δ≤z≤H^(Z−δ) have a power saving. To prove this, subdivide z by dyads and denote its limiting exponent by ζ. Use E=tz|N. For fixed E choose t|E and D|φ(t) in H^o(1) ways, k in O(K) ways, nonzero Y|(at+k) in H^o(1) ways, and U≤H^o(1). Every actual E obeys gcd(E,Y)≤b²: gcd(t,Y) divides gcd(t,k)≤b and gcd(v,Y)=gcd(v,b) since Av+Y=bc/h and gcd(v,c/h)=1. Thus the preceding congruence gives at most H^o(1)(1+ND/E²) possibilities for l. The resulting normalized exponent is at most

    max(s+ζ, M+μ−s−ζ)+κ−w = max(ζ−Z,−ζ) ≤ −δ.

Once N,t,k,Y are given, h and q are fixed. Multiple possible divisors merely enlarge the upper bound.

In the complementary class, the product of all primes of v below H^δ is smaller than H^δ; otherwise the first partial product crossing H^δ is at most H^(2δ)≤H^(Z−δ), a forbidden divisor. Every remaining prime exceeds H^(Z−δ). There is at least one since v has a fixed positive exponent.

If there are at least two such primes, write v=u p r with p,r distinct large primes. Then u≤H^(M−s−2Z+2δ+o(1)); a negative upper exponent means the class is empty. Count t, k and u directly. For a fixed t,k, the possible D|φ(t) and nonzero Y|(at+k) cost H^o(1). Also U≤H^o(1). There is at most one integer V for sufficiently large H: it differs from aFtu/[bφ(tu)] by O(H^(μ+o(1))/min(p,r))=o(1), by the exact equation and |Y|=o(t). For these fixed parameters define L=bVφ(tu) and Q=L−aFtu. The defining equation gives

    (Qp−L)(Qr−L)=L²−Q(L−FY).

Here min(L,aFtu)>F|Y| with a power margin, since L≥φ(tu)≥H^(s−o(1)) and F|Y|≤H^(μ+ρ+o(1))=o(H^s). If Q=0, the original equation demands L(p+r−1)=−FY, impossible. Otherwise its displayed right side is nonzero because it equals aFtu L+QFY and |Q|≤max(L,aFtu). The number of pairs p,r is therefore H^o(1), by the divisor bound on this nonzero integer of polynomial magnitude. The weighted exponent is at most

    s+κ+(M−s−2Z+2δ)−w = 7s−2−2κ−2ρ−3μ+2δ.

With just one large p, u=v/p<H^δ and the same approximation determines V up to O(1). The equation Qp=L+FY has nonzero right side and gives at most one p. The normalized exponent is at most −Z+δ<0.

For every sufficiently small δ, nonnegligible mass therefore requires 2ρ+3μ≤7s−2−2κ+2δ. Take δ↓0 at the already selected limiting dyad exponents. Combining with the centered-divisor bound gives

    2−6s+2κ ≤ 2ρ+2μ ≤ 2ρ+3μ ≤ 7s−2−2κ.

Thus 13s≥4+4κ, contradicting s≤θ<4/13. This yields a fixed power saving depending on θ by the limiting argument. No endpoint estimate or derivative determination follows.
