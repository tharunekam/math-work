# A bound for the actual supporting primes of a rank-two power grid

Let q,r>1 be multiplicatively independent positive integers, M,N≥8, and W={q^i r^j:1≤i≤M,1≤j≤N}. For each w∈W take h(w)=(w+1)/(w−1), clear the common denominators and divide out the gcd to obtain the primitive positive integer set A. Let k be the number of distinct primes dividing sums of two distinct members. There is an absolute c>0 such that, writing L=M log q+N log r and K=max(M,N),

    k+1 ≥ c M N min(M log q,N log r) / [L(1+log K)].

In particular, even with varying independent integer bases, if the two logarithmic side lengths M log q and N log r are comparable, this construction requires ≫|A|/log |A| actual supporting primes. These are the primes left after forming the rational Cayley values and primitivizing. The argument does not bound all possible product-difference rectangles. It allows a weaker conclusion when the logarithmic side lengths are extremely unbalanced.

## Archimedean mass

Take integral s∈[M,3M/2], t∈[N,3N/2]. The quantities q^s−r^t are nonzero by multiplicative independence. For x,y>1, x≠y, the inequality (xy−1)/|x−y|≥min(x,y) follows immediately by multiplication. The logarithm of

    ∏_(s,t) (q^s r^t−1)/|q^s−r^t|

is therefore at least (MN/4)min(M log q,N log r).

## A per-prime lattice estimate

If p divides qr, it divides none of the numerators and contributes at most zero to the logarithm. Otherwise let Λ_h consist of the points (a/M,b/N) with a,b∈ℤ satisfying q^a r^b=1 modulo p^h. This is a full-rank lattice. Its shortest nonzero Euclidean length λ_h is at least both 1/K and h log p/L. For the second bound a nonzero vector gives a nonzero integer

    q^(a₊) r^(b₊) − q^(a₋) r^(b₋),

where a=a₊−a₋ and likewise for b. Its absolute value is at most exp(|a|log q+|b|log r) ≤ exp(L ‖(a/M,b/N)‖), and it is divisible by p^h.

At level h the valuation difference for our product is the difference of the Λ_h-point counts in [1,3/2]×[1,3/2] and [1,3/2]×[−3/2,−1]. These rectangles have equal area. For any full-rank plane lattice with shortest length λ, the count in either rectangle differs from its area divided by the lattice covolume by O(1+1/λ), uniformly in the lattice. To see this, choose a shortest primitive vector of length λ. Extend it to a basis and subtract its multiples from the other vector until the parallel component has size ≤λ/2. The perpendicular spacing δ of rows is at least √3 λ/2, by minimality. The box intersects O(1+1/δ) rows. On each row the count differs from its chord length divided by λ by O(1), including edges of the box. The chord-length function across the rows has bounded total variation and compact support with absolute bounds. Its Riemann sum on any grid of spacing δ differs from the area divided by δ by at most its total variation. Division by λ and the row count prove the estimate.

A positive numerator valuation can occur only when h log p≤3L/2. Using the lattice estimate and dropping deeper nonpositive levels, the total positive logarithmic contribution at p is at most

    O( log p · Σ_(1≤h≤3L/(2log p)) [1+min(K,L/(h log p))] )
     = O( L(1+log K) ).

For the last inequality split at h=L/(K log p). The earlier terms cost O(L). The remaining harmonic segment has ratio at most a constant times K, also when the splitting point lies below 1. All constants are absolute.

## Primes surviving the integer normalization

For an odd p∤qr that gives a positive net contribution, we show p divides a primitive integer edge sum. At an interior (s,t) as above the decompositions s=i+i′, t=j+j′ with all four indices in their prescribed ranges offer at least two consecutive choices independently for i and j. Write w=q^i r^j, w′=q^i′ r^j′. The useful exact identity is

    h(w)+h(w′)=2(ww′−1)/[(w−1)(w′−1)].

If q,r are not both in {1,−1} mod p, choose a numerator divisible by p. Among its decompositions some w is neither 1 nor −1; otherwise variation in the two consecutive coordinates forces both bases into {1,−1}. Thus w′=1/w mod p is distinct from w, both h-values are p-units and their sum is p-divisible. A primitive normalization multiplies by a scalar with valuation −min_W v_p(h(w)), hence cannot remove this edge prime.

If both bases are ±1 and at least one is −1, two distinct grid points have w≡−1 and another has w≡1. The two negative-residue h-values are p-divisible, while the other has negative p-valuation. Their sum remains divisible after normalization.

It remains to treat q≡r≡1 mod p. Put h₀=min(v_p(q−1),v_p(r−1)) and let α,β be the residues of (q−1)/p^h₀ and (r−1)/p^h₀ mod p. They are not both zero. All numerators and all mixed differences in the box have valuation at least h₀. If all numerators have exactly this valuation, the net contribution is nonpositive. Otherwise there is a numerator with valuation greater than h₀, hence sα+tβ=0 mod p. Choose its decomposition with iα+jβ≠0 by varying the corresponding index. The complementary digit i′α+j′β is its negative and differs from it since p is odd. We have distinct w,w′ with v_p(w−1)=v_p(w′−1)=h₀ and v_p(ww′−1)>h₀. Each h-value has valuation −h₀ and their sum has larger valuation. It again survives primitive normalization.

All positive contributions therefore come from the k actual edge primes and possibly p=2. Comparing the preceding archimedean lower bound with the uniform upper contribution per prime proves the assertion. The geometric estimate and the p-adic normalization cases were independently reviewed before this checkpoint. The finite q=2,r=3 replay is a separate numerical check.
