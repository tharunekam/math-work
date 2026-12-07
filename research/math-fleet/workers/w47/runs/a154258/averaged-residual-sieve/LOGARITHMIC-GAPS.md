# The logarithmic threshold for surviving nonsquares

Let S be the distinct eligible A154258 shifts and A(x)=B(log x)²+O(log x) their counting function. At input n an odd composite residual r=n−h, h∈S, survives a cutoff of width d(n) when its least prime factor is at least √n−d(n). Let N*(X) count the **distinct inputs** through X with a surviving nonsquare composite, and N(X) all inputs with a surviving composite. The [additive-width estimate](ADDITIVE-CUTOFF.md) gives N*(X)=o(√X log X) for d(n)=o(log n), and N(X)∼(B/2)√X log X when d(n) is also eventually bounded below by a positive constant.

## Distinct inputs at logarithmic width

If 0<c≤C are fixed and c log n≤d(n)≤C log n eventually, then

    N*(X) ≍_{c,C} √X log X,      N(X) ≍_{c,C} √X log X.

In particular a positive lower fraction of all exceptional **inputs** admit a nonsquare survivor, no matter how small the positive logarithmic coefficient c is.

For the upper bound, put Y=√X and D=max(1,max_{n≤X} d(n))=O(log Y), starting at n=5. The prime-pair upper sieve in the additive-width proof bounds all nonsquare incidences by O(DY)+O(D²log²(3+D)). Square incidences contribute O(Y log Y) using p≤Y and A(2pD+D²)≪(log Y)². Thus N(X)≪Y log Y.

For the lower bound use Theorem 1 of Goldston, Pintz and Yıldırım: for any η>0 a positive lower proportion of primes p have their next prime q satisfying q−p≤η log p. Apply it up to Y/2 with η=c, and discard p≤δY for a sufficiently small fixed δ>0 depending on c. By the prime number theorem, ≫_c Y/log Y such primes remain. For each, choose any h∈S with h≤p. Then n=pq+h≤X for large Y and

    √n−p = (p(q−p)+h)/(√n+p) ≤ (q−p+1)/2 ≤ c log n.

The residual pq is a surviving nonsquare. These witnesses produce distinct n, even across different chosen consecutive prime pairs. For three consecutive odd primes p<q<t the next product qt exceeds pq by q(t−p)≥4q, so the integer intervals [pq+2,pq+p] and [qt+2,qt+q] are disjoint. More distant consecutive-prime pairs are farther apart. Each chosen p contributes A(p)≫_c(log Y)² inputs, proving the lower bound. This disjointness is what permits counting inputs directly from prime-gap information.

## Larger widths short compared with the square root

There is an unconditional order of magnitude for nonsquare **incidences** throughout the range log X≪D=o(√X), with D/log X→∞. Keep the width D fixed across X≤n≤2X. Then

    Σ_{X≤n≤2X} #{surviving distinct nonsquare residuals at n} ≍ D√X.

For Y=√X, any surviving composite has least factor p≥Y−D≥Y/2 eventually. Writing r=pq gives p≤√(2X) and q≤p+2D+D²/p≤p+3D<p², so q is prime. For q>p the two-prime sieve bounds the number of pairs by O(DY/(log Y)²). Each gives at most A(2X)≪log²Y shifts.

For the lower bound, divide [1.1Y,1.2Y] into O(Y/D) intervals each of length at most D. They contain P≍Y/log Y primes. If their occupancies are m_i and their number is K, there are at least (P²/K−P)/2 same-interval unordered pairs by Cauchy–Schwarz. Since D/log Y→∞ this gives ≫DY/(log Y)² distinct pairs p<q with q−p≤D. Every h∈S with h≤p gives X≤pq+h≤2X for large Y and √(pq+h)−p≤(D+1)/2≤D. The map (p,q,h)↦(pq+h,pq) is injective by unique factorization. Multiplication by A(p)≫log²Y proves the result. In this whole range square incidences contribute only O(Y log Y), a vanishing fraction of the total. This last conclusion is weighted by residual incidences.

D. A. Goldston, J. Pintz and C. Y. Yıldırım, *Positive proportion of small gaps between consecutive primes*, Publ. Math. Debrecen 79 (2011), 433–444, Theorem 1. [Paper](https://doi.org/10.5486/pmd.2011.5140)
