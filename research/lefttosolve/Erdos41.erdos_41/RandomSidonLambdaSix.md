# A cubically dense Sidon row with a uniform sixth-moment bound

There is one increasing positive integer sequence A=(a_n) with unique unordered two-sums, repetitions allowed, such that

    liminf A([1,X])/X^(1/3) >= 2878/3125,
    limsup a_n/n^3 <= 30517578125/23838140152 < 13/10,
    || sum_{a in A} z_a e(at) ||_{L^6(R/Z)} <= C_A (sum |z_a|^2)^(1/2)

for every finitely supported complex weight. Every tail contains six distinct sites supporting an equality of two triples. In particular the global sixth-moment boundedness used for remote-prefix spectral leakage, even on arbitrary subrows with arbitrary coefficients and with every individual two-sum unique, is compatible with an eventual cubic coefficient strictly below 2. Neither the optimal Gaussian sixth constant nor zero primitive triple collisions is claimed. The coefficient here is asymptotic.

## Random sites and the collision integral

Select each positive integer x independently with probability c x^(-2/3), c=2/5. Delete the greatest site of every nontrivial equal-two-sum record. A four-distinct-site record has exactly one orientation

    u < v < w < x,       u+x=v+w.

The expected number through X is (3c^4 I+o(1))X^(1/3), with

    I = int_0^1 t^(-2/3) int_t^((1+t)/2) [s(1+t-s)]^(-2/3) ds dt.

Indeed, for fixed large x the sum is (c^4 I+o(1))x^(-2/3) by Riemann approximation. On u<=epsilon x the unrestricted convolution sum over v+w=x+u is O(x^(-1/3)), by splitting at the midpoint and summing v^(-2/3). The contribution to the fixed-x sum is therefore O(epsilon^(1/3)x^(-2/3)), including all the weights. Away from u=0 all coordinates lie in [epsilon x,x]. Three-distinct-site records are progressions u+w=2v; summing w_u w_w=O(v^(-1/3)) and multiplying by w_v shows that the expected total is O(log(2X)). Here w_x=x^(-2/3).

The same leading four-site count holds almost surely. Uniformly in any fixed site y<=X, the expected number of configurations containing y after omitting its selection probability is O(log(2X)). To see this, sum over a+b=k and use the preceding convolution O(k^(-1/3)) against |k-y|^(-2/3), with 1<=k<=2X and k not equal to y; if the sign makes the third site y+k, the same bound follows directly. Splitting at y/2 and 2y or summing the singularity on the middle interval gives the uniform logarithm. For M=X^(99/100), records touching a site below M thus have expectation O(M^(1/3)log(2X)); this is power-smaller than X^(1/3). For the remaining four-site indicators, disjoint supports are independent. Distinct intersecting records cannot have equal supports (the sorted orientation is unique). If their intersection has s=1,2,3 sites, their two nonproportional linear equations give O(X^(6-s)) assignments for each of constantly many identifications. Their joint probability is O(M^(-2(8-s)/3)). The diagonal contributes O(X^(1/3)). Each variance term has exponent strictly below 2/3. Markov for the discarded low-site tail and the progressions, and Chebyshev for the high-site count and the raw singleton count, have summable failure probabilities along X=floor((1+1/j)^r) for every fixed positive integer j and any fixed positive relative error. Intersect these probability-one events over j and rational tolerances and interpolate between consecutive endpoints by monotonicity. Almost surely raw count is (3c+o(1))X^(1/3) and the deleted count is at most (3c^4 I+o(1))X^(1/3).

## Certified constant

Set t=x^3, s=y^3. The integral becomes 9 times the integral of (1+x^3-y^3)^(-2/3) over 0<=x<=1, x<=y<=b(x)=((1+x^3)/2)^(1/3). Parameterize y=(1-z)x+z b(x); the Jacobian factor b(x)-x decreases because b'(x)<=1/2. On each mesh square, use its left x endpoint for the width and the positive x^3, and its upper right endpoint for y. The companion BigInt verifier rounds b upward to a multiple of 10^(-6), and rounds every inverse power upward at the same precision using cubing and integer comparisons. Its interval denominator is positive on every square. The 192^2-square bound is

    I <= 25676854686382372992 / 7077888000000000000 < 109/30.

Consequently 3c(1-c^3 I)>=2878/3125. Inverting the count gives the asserted cubic price.

## Uniform restriction on all coefficients

On each dyadic block [L,2L), couple the nonuniform sample below independent Bernoulli selectors of probability c L^(-2/3). With exponentially small probability in L^(1/3) the dominating sample has more than ceil(L^(1/3)) sites. Conditional on its size the latter sample is uniform, so if its size is small enough it extends to a uniform subset of exactly ceil(L^(1/3)) Fourier characters. Burstein, Iosevich and Krause, *Bourgain's Λ(p) selection theorem: a greedy proof with polynomial failure bounds*, Theorem 1.1 at p=6, bounds the probability of failing their dimension-independent Λ(6) bound by 1/L. This inequality is hereditary on subsets. Borel–Cantelli gives the same bound simultaneously on all sufficiently large dyadic blocks. The finitely many earlier blocks each have a finite bound. The dyadic Littlewood–Paley inequality on the circle, followed by the triangle inequality in L^3 for the squares of the block sums, gives a global bound with the square-sum of the coefficients on the right. Deletions preserve it. Selection theorem: https://arxiv.org/abs/2609.12566 .

## Forcing genuine triple collisions throughout the tail

Let L_1=10^4, L_(j+1)=L_j^2. Plant G_j=L_j(100+{0,1,3,7,15,20}), retaining the entire deterministic union G. Each six-site prototype has distinct positive site differences by inspection, and the equality 1+7+15=0+3+20. Its translates and dilates preserve both properties. For a two-sum comparison in the whole planted set, cancel common sites. The net contribution at its largest participating scale has magnitude at least L_j unless its coefficients give an internal equality at that scale. With four slots at most, unequal numbers of same-scale positive and negative sites cannot give equality because their coefficients lie in [100,120]; equal numbers give only identical pairs by the finite Sidon property. The lower-scale contribution has magnitude at most 480 L_(j-1)<L_j. Thus G is Sidon.

Remove from the random sample any site already planted. For every nontrivial mixed two-sum comparison delete the largest *random* site, regardless of the relative heights of its planted sites. To bound the number deleted at or below X, all random participants are at most X. At the highest planted scale the nonzero net contribution has magnitude at least L_j by the same marker argument (there are at most three planted slots); smaller planted sites contribute at most 360 L_(j-1). Thus L_j=O(X), and there are O(log log(3X)) possible plants. With one plant and three distinct random sites the anchored triple estimate above is O(log(2X)) uniformly for plant values O(X); with repeated random sites the equation has at most two random parameters satisfying a relation with nonzero coefficients in {1,2}, so Cauchy–Schwarz and square-summability of (w_x) give O(1). With two plant slots there are at most two random parameters; the same bound applies. With three plant slots the sole random site is fixed by the choices. A configuration in which the plant is repeated counts according to its number of slots and the same estimates apply. The expected number of mixed deletions through X is therefore polylogarithmic. Markov and the preceding countable geometric interpolation make these deletions o(X^(1/3)) almost surely. Each high dyadic block contains at most six planted sites, giving uniformly bounded additional block Λ(6) norm. This proves all four conclusions for a single realization.

Native finite verification: `node verify_random_sidon_lambda6.js`. Receipt: `checks/random-sidon-lambda6-integral.json`. The probabilistic existence proof and the cited analytic selection theorem are mathematical arguments; the exact finite calculation certifies the constant only.
