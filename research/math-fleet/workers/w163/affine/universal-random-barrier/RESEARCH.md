# Universal independent-plane random barrier, including linear direction multiplicities

Continuation of 72c8a3aced3538ac3608e482ac77295caee9174d, affine/adaptive-switch-barrier/GENERAL_BOUNDED_CLASS.md. This removes the sublinear direction-multiplicity restriction from the qualitative obstruction, and improves the lower constant even for sparse directions. Analytic research only; not a root solution.

## Statement

Let X be any N-point binary affine restriction, m=max_d m_d where m_d counts unordered distinct pairs with nonzero difference d. Independently assign a fair bit to each represented two-dimensional direction plane and color each triangle by its plane bit. Then, for every fixed 0<epsilon<1, with probability tending to one as N tends to infinity, simultaneously for EVERY adaptive pair switch and BOTH colors, the resulting coloring has a monochromatic set of size

    floor((1-epsilon)*sqrt(6 log_2(N/sqrt(m)))).

The probability of failure is at most exp(-Omega(N^3/(m^(3/2)*(log N)^4))) for sufficiently large N (uniform in the shape of X and m, with epsilon fixed). Since m<=N/2, this implies a universal lower bound asymptotic to at least (1-epsilon)*sqrt(3 log_2 N), with no direction-multiplicity assumption. If m<=N^beta for a fixed 0<=beta<=1, the leading lower constant is sqrt(6*(1-beta/2)) up to arbitrary fixed slack; this improves the direct sublinear-class bound sqrt(6*(1-beta)).

Consequently independent plane signs, even on the full binary affine space and followed by arbitrary adaptive pair switching, cannot typically supply a family beating the quadratic-exponent Ramsey scale. This is a probabilistic obstruction, not a proof that exceptionally chosen signs cannot work.

## Matching-sampling extraction

Fix any X and m>=1. Choose each vertex independently with probability p=1/sqrt(m). The sample size has mean s=N/sqrt(m)>=sqrt(2N) and variance at most s. By Chebyshev, with probability 1-O(1/s) it lies in [s/2,2s].

For any fixed nonzero direction d, the unordered pairs {x,x+d} lying in X form a matching (each vertex has at most one partner). Their survival indicators in the random sample are therefore mutually independent Bernoulli(p^2). The expected surviving multiplicity is m_d p^2<=1. For every integer t>=1 the union bound over t pairs gives

    Pr(m_d(Y)>=t) <= binom(m_d,t) p^(2t) <= 1/t!.

There are at most binom(N,2) represented directions. Take t=ceil(4 log_2 N). Since t!>=2^(t-1), the probability ANY surviving direction has multiplicity >=t is at most N^2*2^(1-t)=O(N^-2). Thus for all sufficiently large N there exists a deterministic restriction Y with

    N/(2 sqrt(m)) <= n:=|Y| <= 2N/sqrt(m),
    max_d m_d(Y) < t.

Choose such a Y independently of the random plane bits (for example the first valid subset in a fixed enumeration). This extraction is valid in every ambient dimension; it does not require a Sidon subset of a prescribed size or a density hypothesis.

## Apply the class-size theorem

Within Y, a direction plane has at most B=2t triangles: fix a nonzero direction of that plane; every triangle contains exactly one edge of that direction, and for each such edge there are at most two possible third vertices within that plane coset. Restricting the independent original plane bits to the represented planes of Y preserves their joint independence.

Thus n/B >= N/(4t sqrt(m)), tending to infinity uniformly. The preceding arbitrary-class theorem gives, for every fixed eta>0, simultaneous monochromatic sets on Y for every pair switch of size floor((1-eta)*sqrt(6 log_2(n/B))). Since

    log_2(n/B) >= log_2(N/sqrt(m))-O(log log N),
    log_2(N/sqrt(m)) >= (1/2)log_2 N,

choosing eta=epsilon/2 yields the claimed lower size for all sufficiently large N. For any switch on X, its restriction to Y is a switch on Y; hence the simultaneous event on Y implies the universal event on X, WITHOUT a union bound over all pair labels on X.

For the quantitative failure estimate, the earlier theorem has fixed-offset failure at most exp(-c n^3/(B k^6)); after union over all 2^binom(n,2) switches on Y and two colors, the failure is at most exp(-c' n^3/(B k^6)) since n/(B k^6) tends to infinity. Here n>=N/(2 sqrt(m)), B<=O(log N), and k^6=O((log N)^3). This yields the asserted exponent. Bounds are uniform in the original restriction and m.

## Audit and limitations

The exact finite audit verifies the matching structure and the distribution of selected direction multiplicities at p=1/2 via exhaustive vertex-subset enumeration. It separately checks actual direction multiplicities in random samples of large dense and sparse restrictions. No finite check is claimed to establish the asymptotic probability proof. The extraction and Suen inputs are classical; external priority of their application to adaptive plane switching has not been established. The earlier five Lean helpers are still awaiting pinned hosted verification; this note is not kernel-formalized and no stock root checker was run.

**Next mathematically relevant regimes:** (i) deliberately correlated plane bits, especially nonlinear correlations not equivalent to a low-entropy adaptive correction of independent bits; (ii) deterministic recursive templates where the rare event of no usual-scale monochromatic sets is enforced by construction. The independent-plane ensemble is now obstructed on every binary affine restriction, even with unrestricted adaptive pair switches, so simply escalating direction multiplicities is not a viable typical random strategy. Erdős 161(i) remains open.
