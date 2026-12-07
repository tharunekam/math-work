# A lower bound for every short interval of the totient-ratio distribution

Let μ be the limiting law of φ(n)/n and F its distribution function. For each compact subinterval K of (0,1), there are c_K>0 and h_K>0 such that every interval [u,u+h] contained in K with 0<h<h_K satisfies

    F(u+h)−F(u) ≥ c_K h/[log(1/h)]⁶.                                    (1)

The proof uses the prime number theorem in short intervals. An elementary change of variables gives the corresponding bound for multiplicative windows on K. On F(K) the inverse distribution function has modulus of continuity O(δ log⁶(1/δ)). At any point of finite upper density, including every point with derivative zero, the local dimension exists and equals one. Estimate (1) permits finite positive derivatives and leaves the original prize question open.

Toulmonde proves a lower bound by a power of the interval width and studies the same derivative question in *Sur les variations de la fonction de répartition de φ(n)/n*, Journal of Number Theory 120 (2006), 1–12. We make no claim of priority for (1). [Toulmonde](https://doi.org/10.1016/j.jnt.2005.10.015)

## The prime sum

Fix a=567/1000 and b=995/1000. For large real q, the prime number theorem of Guth and Maynard gives

    π(q+v)−π(q) = (1+o(1)) v/log q

uniformly for 4qᵃ≤v≤qᵇ. Their Corollary 1.3 applies with a strict exponent margin since a>17/30. Beyond q^0.99 partition the interval into adjacent pieces of length comparable to q^0.98, including the final piece by choosing pieces of equal length. Every piece remains inside the range of the corollary at its own left endpoint. The same tiling covers any v up to a fixed multiple of q with left endpoint comparable to q. The passage from prime powers to primes contributes o(v/log q), since a>1/2. [Guth and Maynard, *New large value estimates for Dirichlet polynomials*, Corollary 1.3](https://annals.math.princeton.edu/2026/203-2/p06)

Let r range in a fixed compact subset of (0,1], let g>0 be small, and put q=r/g. For a prime p=q+v in the displayed range define

    g_p = g v/(q+v),       ℓ=log(1/g),       ℓ_p=log(1/g_p).

Partial summation gives, uniformly in r,

    Σ_(4qᵃ≤p−q≤qᵇ) [1/(p−1)] (g/g_p) (ℓ_p/ℓ)⁴
          → ∫_a^b (2−t)⁴ dt > 1.                                        (2)

Indeed g/[g_p(p−1)]=(1+o(1))/v. Uniformly over the range, ℓ_p/ℓ = 2−log(v)/log(q)+o(1). For a fixed smooth function W(t)=(2−t)⁴, partial summation against A(v)=π(q+v)−π(q) uses the kernel W(log(v)/log(q))/v. Replacing A(v) with v/log(q) incurs o(1), because the integrated absolute derivative times v/log(q) and its endpoint terms are bounded. The main term is the integral of W over [a,b] up to o(1). The fixed lower multiplier 4 shifts the endpoint by log(4)/log(q), which vanishes. The integral is ((2−a)⁵−(2−b)⁵)/5 and is strictly greater than one by the integer inequality 1433⁵−1005⁵>5·1000⁵. Fix a threshold Q so that the sum in (2) is at least one for all q≥Q and all r in the compact set.

## A tree of disjoint prime patterns

To bound the mass of [u,u+h] let t=u+h/2, δ=h/4, H=1/δ and L=log H. A prefix with ratio in [t,t+δ] followed by loss at most δ stays strictly inside the required interval. The random Euler product selects each p independently with probability 1/p.

Construct a finite seed above t. Starting with product 1, multiply successive factors (1−1/p) over the primes p>Q as long as the multiplication would leave the ratio strictly above t. Stop before the first multiplication which would leave it at or below t. The product over these successive primes tends to zero. Since t stays in a fixed compact set bounded away from zero and one, all seeds belong to a fixed finite set. For the last retained ratio r one has r>t and q=r/(r−t) at least the next unused prime. All selected primes thus lie below q. Take Q large enough throughout for (2) and the estimates below. If the seed has gap g=r−t≤δ it is already terminal.

From an eligible node with g>δ every chosen p>q is new, and the new gap from t is exactly g_p=g(p−q)/p. The odds cost of this branch is 1/(p−1). We use two alternatives.

* If δ≥g^(2−a), take one prime that puts g_p in [δ/8,δ/4] and stop. The allowed primes form an interval of length comparable to qδ/g at ordinates comparable to q. Indeed its endpoints are q/(1−δ/(8g)) and q/(1−δ/(4g)). The length is at least a compact-set constant times qᵃ because r=qg is bounded away from zero. The short-interval theorem, with tiling when needed, supplies total odds at least c δ/(g log q). Here q≤H, so the bound is at least c δ/(gL).
* If δ<g^(2−a), take all primes in (2) as separate branches. Each has g_p≥g^(2−a)>δ for large q since p−q≥4qᵃ and r≤1. Also g_p/g≤q^(b−1), which is at most 1/2 on enlarging Q. The next target parameter is q_new=q(p−1)/(p−q)>p. This preserves eligibility. The ratios remain above t, so the same compact lower bound on r applies throughout.

For fixed δ this is a finite tree of bounded depth because the gap at least halves at each branching step. Distinct terminal paths give different sorted prime patterns. No terminal path extends another.

## Summing the branches

At any node with g>δ let V be the sum of the products of odds over all its terminal continuations. The following lower bound holds all the way back to the seed:

    V ≥ c (δ/g) ℓ⁴/L⁵.                                                     (3)

At the one-prime stopping rule it follows from the direct lower bound and 0<ℓ≤L. At a branching node, insert (3) at each child, multiply by its odds, and sum. Formula (2) gives precisely (3) at the parent. Backward induction therefore proves (3). At the seed g is bounded above by a small constant, so ℓ⁴/g is bounded below by a positive constant. If the seed was terminal its continuation weight is one. The finitely many possible seed weights are all bounded below as well.

All selected primes are below H³ for large H. At branching nodes p<2q≤2H. The stopping rule uses p≤4q/3. Realize each terminal pattern by requiring these primes, and no others through H³, to be selected. The probability is its odds product times ∏_(p≤H³)(1−1/p), which is bounded below by a constant times 1/L by Mertens. Sum the disjoint events. Independently, the expected remaining ratio loss is at most Σ_(p>H³)1/p²=O(H⁻³). The probability that the remaining loss exceeds δ is O(H⁻²). This last independent factor tends to one. The result is a lower bound c δ/L⁶ on the full interval probability, which proves (1).

For the inverse regularity put d=F(u+h)−F(u). If d≥h the inverse increment is at most d. If d<h then log(1/h)≤log(1/d), so (1) gives h≤C_K d log⁶(1/d). In particular the inverse is locally Hölder of every exponent less than one. At a finite-upper-density point the symmetric increment is bounded above by Ch and below by ch/log⁶(1/h). Taking logarithms and dividing by log h squeezes its local dimension to one. Both claims are independent of a Lean verdict for the unrestricted prize problem.

## Why uniform lower mass leaves the prize open

There is a strictly increasing continuous singular CDF with an even larger lower bound c h/log(1/h) on every short interval and with no finite positive derivative anywhere in (0,1). Construct its law by independent binary digits. At levels 2^j use probability 1/4 of digit one, and at the other levels use fair digits. Every dyadic interval of length 2^(−n) has mass at least 2^(−n) times (1/2)^(1+floor(log₂ n)), hence at least 2^(−n)/(2n). Every interval of length h contains a dyadic interval of length at least h/4. The law has no atoms, has full support, and is singular by the strong law on the sparse biased coordinates.

If a finite positive derivative L existed at x, the normalized masses of the nested dyadic intervals containing x would tend to L. Indeed both endpoints are within the interval length of x, and subtracting the first-order expansions at the endpoints gives this limit even if x approaches an endpoint. At infinitely many biased splits, the child density is exactly 1/2 or 3/2 of the parent density. This contradicts convergence to L>0. The same argument using a fixed binary expansion applies at dyadic x. Additional information about the totient law is essential for the original derivative question.
