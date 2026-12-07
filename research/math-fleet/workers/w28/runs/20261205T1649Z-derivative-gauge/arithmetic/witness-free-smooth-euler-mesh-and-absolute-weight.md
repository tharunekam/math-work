# Witness-free small defects at every centre, and an absolute bound on their large smooth cores

Throughout let 0<x<1. The last two marked primes are r<p=P with κP≤r<p, where κ>0 is fixed. The positive squarefree terminal is m=Brp with P⁺(B)<r. Its true two-prime defect is Δ=e_m/e_B=rp−Q_B(r+p−1). There are two complementary conclusions. Arbitrarily small actual defects occur at every centre without any preceding prime of prescribed positive-power size. Their weighted contribution is absolutely summable on a quantitative large-core sector, even when there are zero medium witnesses. A separate Fourier construction in polynomial-witness-free-prime-blocks.md reaches polynomial-size bases in the bounded-relative-height sector. The Hilbert-cube proof here uses only elementary prime-distribution inputs and gives an independent route to the pointwise examples.

## Uniform approximation using only primes at most Y

Write l(t)=log(t/(t−1)) for t>1. Fix a compact [a,b]⊂(0,∞) and any M>0. For every sufficiently large Y and every target v∈[a,b], there is a squarefree B with P⁺(B)≤Y and

    0≤v−Σ_(p|B) l(p) ≤ Y^(−M).                                      (1)

The construction can be chosen with Y^c₁/log Y≪log B≪Y, with a fixed c₁∈(0,1) depending on M. The estimates uniform in v are important here because the target will depend on both large primes.

### Many independent switches on one scale

For each fixed k≥1 and all sufficiently large Z there exist k positive integers h₁,...,h_k≤(log Z)^C_k such that at least Z/(log Z)^C_k pairwise disjoint cubes

    {t+Σ_(i∈I)h_i : I⊂{1,...,k}}

consist entirely of distinct primes in [Z,2Z]. To verify this, start with all primes in the interval, of size ≫Z/log Z by the prime number theorem. Suppose there are n≫Z/(log Z)^A anchors of cubes using j common increments. Partition the ambient interval into blocks of integer length H=ceil((log Z)^(2A+4)). Cauchy's inequality gives ≫n²H/Z pairs of different anchors in a common block. At most 3^j n of these have positive difference equal to a difference of existing subset sums. Discard those and choose by pigeonhole some positive h≤H accounting for ≫n²/Z of the remaining pairs. Their smaller anchors now start (j+1)-cubes, entirely among the initial primes. Excluding the old differences ensures all new vertices are distinct. This induction through fixed k retains ≫_k Z/(log Z)^(2^k) anchors, with constants changeable by enlarging C_k. At the end at most 4^k different anchors can overlap a given cube because their differences belong to the difference set of its vertex offsets. Greedy selection gives the claimed disjoint collection. No conjecture on a prescribed prime tuple or prime gap is used.

In each cube choose either all even-parity or all odd-parity vertices. The change from the lower-loss choice to the higher one is strictly positive and lies between constant multiples, depending only on k, of

    (∏h_i)/Z^(k+1).

Indeed for k≥1, (−1)^k l^(k)(t)=(k−1)![(t−1)^(−k)−t^(−k)] is positive and comparable with t^(−k−1) on [Z,2Z]. Iterating the fundamental theorem of calculus writes the absolute mixed finite difference as the integral of this derivative over the k-dimensional increment box. All cubes have the same fixed steps. Each switch is at most Z^(−k−1+o(1)), while their total adjustable loss is at least Z^(−k−o(1)). The lower-loss baseline, summed on any such disjoint collection, is O_k(1/log Z), since it uses only primes in [Z,2Z].

### Filling the intervals without losing the target

Choose a fixed integer K and exponents 1>a₁>...>a_K>1/2 with (K+1)a_K>M. On each Z_k=Y^a_k choose the above disjoint switches of order k, increasing the k=1 collection to the greedy size ≫Z₁/(log Z₁)^2 guaranteed directly by the induction. The strips [Z_k,2Z_k] are mutually disjoint for large Y. Reserve the lower-loss option at *every* switch before choosing the coarse approximation; their full required baseline is O_K(1/log Y) and hence below a/2 eventually.

Choose 0<b₀<c₀<1/2 with log(c₀/b₀)>b+1. The prime block Y^b₀<p≤Y^c₀ contributes total loss log(c₀/b₀)+o(1), by Mertens' reciprocal-prime estimate, and its largest individual loss is O(Y^(−b₀)). This block is disjoint from the switches. Fill the target after subtracting their baseline by consecutive primes of this block from below, up to error O(Y^(−b₀)). Next use the disjoint primes in [Y/2,Y]: their total loss is ≫1/log Y, their largest term is O(1/Y), and they fill the remaining loss from below to O(1/Y). The total-loss lower bound here follows directly from the prime number theorem in a dyadic interval.

In any finite positive list with largest term d and total at least the required amount, stopping immediately before the first running sum that exceeds the amount leaves an error at most d (use the whole list at equality). Apply this successively to the switches for k=1,...,K. The incoming error to the first is O(1/Y), smaller than its total Z₁^(−1−o(1)) because a₁<1. For each k>1 the previous error is at most Y^(−k a_(k−1)+o(1)), smaller than Y^(−k a_k−o(1)) because a_(k−1)>a_k strictly. The last error is at most Y^(−(K+1)a_K+o(1))≤Y^(−M). All choices use disjoint primes, proving (1). Either parity of every first-order switch supplies one prime ≥Z₁, so log B≫Z₁/log Z₁. The upper bound follows from Σ_(p≤Y)log p≪Y. [Mertens' elementary prime estimates](https://personal.science.psu.edu/rcv4/FACPRIM.pdf#page=154)

## Consequence at any individual real centre

Fix L>3 and 0<δ<1. For every sufficiently large comparable prime pair κP≤r<p=P take Y=P^δ. One can choose a squarefree B from primes ≤Y such that

    T_(Brp)=(1+o(1))P^L,        Δ is comparable with P^(3−L).

Indeed put v=−log[(x+P^(−L))/((1−1/r)(1−1/p))]. This stays in a compact subset of (0,∞) for fixed x as P grows. Apply (1) with δM>L, so φ(Brp)/(Brp) lies between x+P^(−L) and (x+P^(−L))exp(P^(−δM)). It is strictly above x, has the claimed time, and satisfies the original prime cutoff P≤T_m. The exact inverse two-prime identity with y=rp/(r+p−1) yields Δ=rp(y−1)/(1+xT_m+y−1), giving the defect estimate. In particular any desired positive-power witness threshold can be avoided by choosing δ strictly smaller. The pair itself can be chosen generic, for example r<p<2r excludes r|(p−1) for odd primes. Arbitrarily large close prime pairs exist, for instance by the prime number theorem and averaging the gaps in a dyadic interval. Nothing in the construction needs a changing x or a density assumption. It rules out a universal pointwise implication from small Δ to the existence of an earlier power-size prime.

These bases are large. In the construction log B≫P^(δa₁)/log P and log B≪P^δ. At the specified polynomial terminal time, every fixed V_j(Brp) is exponentially small in P^(δa₁)/log P, after absorbing polynomial factors. The following estimate controls the entire corresponding region including alternative representations.

## Absolute large-core bound, without a witness hypothesis

Fix K>0, 0<ε<1, take 0<Δ≤K and define

    h=log B/log(max(2,P⁺(B))), with h=0 for B=1,
    A(P)=P^(131/208) log³(2P).

If additionally p−r≤C P^θ, 0≤θ≤1 fixed, one may use A(P)=1+P^max(0,2θ−1) instead; the smaller of valid bounds works up to constants. For each fixed j≥0 and β>0, the following positive series is finite for every fixed x:

    Σ_m  V_j(m) min(1,Δ) exp[(1−ε)h log(2+h)]
             /[P A(P)(log(2P))^β] < ∞.                                (2)

Under bounded upper symmetric Euler density at x the same statement holds with β=0. There is no bound on N, on the absolute terminal defect or on T_m above. For example, in this density regime the undamped mass over all horizons is O(e^(−M)) whenever

    (1−ε)h log(2+h) ≥ log P+log A(P)+log⁺(1/Δ)+M.

With generic gaps and Δ≥P^(−λ) this gives absolute convergence past h≥(1+131/208+λ+d)log P/log log P for any fixed d>0; for sqrt(P) gaps replace 131/208 by zero. The extremely smooth bases constructed by the Hilbert cubes above fall in this absolutely summable region. The separately constructed polynomial bases have bounded relative height and can lie outside this estimate. The estimate leaves moderate relative heights as a possible source of genuine weight.

### Reciprocal height moment

All squarefree products of primes ≤Z have total reciprocal weight ∏_(l≤Z)(1+1/l)≪log(2Z). Normalize these weights. Then the selected prime l has probability 1/(l+1), independently. For h_Z=log B/log Z and λ≥0, convexity and the first Mertens estimate give

    log E exp(λh_Z) ≤ Σ_(l≤Z) [exp(λ log l/log Z)−1]/l
                     ≤ (exp λ−1) Σ_(l≤Z) (log l)/(l log Z) ≪ exp λ.

Use λ=log(2+u) in Markov's inequality. Uniformly for u≥0, Z≥2 one obtains Pr(h_Z≥u)≤exp[−u log(2+u)+O(1+u)]. Splitting h_Z into unit intervals gives a uniform bound for E[(1+h_Z)^k exp((1−e)h_Z log(2+h_Z))] at every fixed k≥0 and e>0.

To use actual h, group log(max(2,P⁺(B))) between consecutive endpoints in a geometric partition of ratio 1+σ, starting at log 2, and let log Z be the upper endpoint. Then h≤(1+σ)h_Z. Choose σ small in terms of ε, so the loss from this replacement in (1−ε)h log(2+h) still leaves a strict margin below h_Z log(2+h_Z); additive O_ε(h_Z) is harmless. Sum the reciprocal moment on each bin at cost O(log Z). The sum of log Z over bins up to 2Y is O_ε(log(2Y)). Consequently the reciprocal sum for B with P⁺(B)≤2Y and the weight (1+h)^j exp[(1−ε)h log(2+h)] is O_(ε,j)(log(2Y)).

### Pair count and absolute summation

On Y≤P<2Y, q=Q_B=(rp−Δ)/(r+p−1) is comparable with Y, T_m min(1,Δ)≤T_B rp≪Y³, log T_m≫log Y, and log m/log T_m≪1+h. For each fixed B the count of allowable pairs is O(A(Y)); see the fixed-core square-shell and unsieved Huxley counts in factorial-small-defect-medium-witnesses.md. The latter has uniform absolute error down to zero strip width; its corrected external theorem is cited there. Each pair has rp≫Y². Thus the contribution to (2) of the entire dyad is O((log Y)^(−1−β)), by the reciprocal height bound for B. Sum over Y=2^l. This proves absolute convergence for β>0 without density.

With finite upper density we may also use that the unweighted reciprocal sum for all admissible B in this dyad is O_x(log Y/Y). Indeed each B is a prefix support using primes ≤2Y and has x+c/Y≤φ(B)/B≤x+C/Y. The ordinary independent prefix through a large fixed multiple of Y has its exact-pattern atom ≫1/(B log Y). The independent tail has expected Euler loss O(1/Y), so conditional probability bounded below of remaining within O(1/Y) of x; apply the bounded upper density to the full law. For each log-smoothness bin apply Hölder to this reciprocal hit mass and the previously proved exponential moment with a slightly smaller ε. Specifically choose 0<d<ε/4, raise the weighted integrand to 1/(1−d), and use the hit estimate with power d. The bin costs O((log Z)^(1−d) (log Y/Y)^d). Summation over the geometric log Z bins gives O_ε(Y^(−d) log Y). The dyadic series now converges even at β=0.

For perspective, x=3/4 already supplies an exact witness-free pair of modest size. Take B=5·29·37=5365, r=617 and p=2347. Both final numbers are prime, 4φ(Brp)−3Brp=3, and Δ=1/11. All earlier primes are below sqrt(p) since 37²<2347. This finite example and the universal construction address occurrence. The absolute estimate addresses actual weight. They do not give the unrestricted signed upper bound in the moderate-height, bounded-witness residual.
