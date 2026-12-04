# Erdős126: translated-box obstruction for all aspect ratios of rank-two integer power grids

Status: research-only theorem, not a root solution, not Lean checked, and not a literature novelty claim.

Prior work: W10's immutable checkpoint 921153073059e30f93e7e9902f610e92fd799224, especially reciprocal/rank-two-grid.md, established the bound with the factor min(M log q,N log r)/(M log q+N log r). Credit the earlier W10 derivation for the lattice discrepancy and p-adic primitivization argument. This continuation changes only the comparison product; the resulting uniform theorem eliminates the balance hypothesis.

## Theorem

Let q,r>1 be multiplicatively independent integers, M,N>=8, and W={q^i r^j: 1<=i<=M, 1<=j<=N}. Primitivize the positive rational Cayley values h(w)=(w+1)/(w-1) to a positive integer set A by clearing denominators and dividing by their common gcd. Let k count the distinct primes dividing sums of two distinct members of A. There is an absolute constant c>0, independent of the bases and aspect ratio, such that

    k+1 >= c MN/(1+log max(M,N)).

In particular k is bounded below by a positive constant times |A|/log |A| for growing grids. Even arbitrarily unbalanced logarithmic side lengths cannot solve the registered isLittleO root using these full integer power grids with M,N>=8. This does not exclude sparse exponent sets, noninteger rational bases, higher rank, other product-difference rectangles, or arbitrary positive integer sets.

## New translated comparison

Set L=M log q+N log r, K=max(M,N), d=floor(M/2), e=floor(N/2), and let I be the integer rectangle [M,floor(3M/2)] x [N,floor(3N/2)]. Compare

    P = product_(s,t in I) (q^s r^t-1)/(q^(s-d) r^(t-e)-1).

Both exponent boxes are positive; the denominator box is just a translate. Writing X=q^(s-d)r^(t-e)>1 and T=q^d r^e>1, each factor is (TX-1)/(X-1)>T. There are at least MN/4 factors and d>=3M/8,e>=3N/8. Hence

    log P >= (3/32) MN L.

This replaces the old positive-versus-mixed-sign comparison and gains the whole L instead of the smaller logarithmic side length. The denominator exponents need not be decomposable as two grid vertices.

## Uniform local estimate

Primes dividing qr contribute zero to P, since both exponents in every factor are positive. For p not dividing qr and h>=1, let Lambda_h be the lattice of (a/M,b/N) with integer a,b and q^a r^b=1 mod p^h. For negative exponents the congruence uses inverses. This is a full-rank lattice. Its shortest nonzero length lambda satisfies lambda>=1/K and lambda>=h log(p)/L: a nonzero vector yields a nonzero integer difference of positive powers by multiplicative independence, divisible by p^h and with absolute value at most exp(L lambda).

At each level h the net count is the number of lattice points in the normalized I box minus the number in its translate by (-d/M,-e/N). To treat integer endpoints exactly use the real closed rectangles with upper endpoints floor(3M/2)/M and floor(3N/2)/N; translation gives identical area and bounded perimeter. For any full-rank plane lattice of shortest length lambda, both closed rectangle counts differ from area/covolume by O(1+1/lambda), with an absolute constant. Proof: extend a shortest primitive lattice vector to a basis, reduce the parallel component of the other vector to at most lambda/2, so perpendicular row spacing delta>=sqrt(3)lambda/2. The number of rows meeting the bounded box is O(1+1/delta). Counting equally spaced points on each row costs O(1) error. The chord-length function of a rectangle has uniformly bounded variation, so summing the row chord lengths differs from area/delta by O(1), including boundary rows. Divide by lambda. This is the same discrepancy lemma used in the prior checkpoint.

For h log p>3L/2 all numerator counts vanish, so those levels are nonpositive. Thus the positive logarithmic contribution at any prime is at most

    O(log p * sum_(1<=h<=3L/(2 log p)) (1+min(K,L/(h log p))))
      = O(L(1+log K)).

For completeness, put X=L/log p. The number of levels is O(X). Up to h<=X/K the min-term contributes at most X. For the rest the harmonic sum is at most O(X(1+log K)); if X/K<1, the upper limit is less than 1.5K, giving the same bound. If the upper limit is below 1 there is no contribution.

## Survival of all odd positive-contribution primes

For any odd p with net positive valuation of P, p does not divide qr and some numerator is divisible by p. The prior normalization argument applies unchanged, with the following explicit verification of its only denominator-dependent case.

Every numerator exponent (s,t) in I has decompositions (i,j)+(i',j') with independent consecutive choices of i,j; the complements are in the grid. The identity

    h(w)+h(w') = 2(ww'-1)/((w-1)(w'-1))

holds. If q,r are not both in {1,-1} mod p, some decomposition of a p-divisible numerator gives w neither 1 nor -1, since otherwise consecutive choices in both coordinates would force both bases into {1,-1}. Then w'=1/w mod p differs from w, both h-values have valuation zero, and their sum has positive valuation. Scaling to the primitive set subtracts min_W v_p(h), which is <=0, so the edge remains divisible.

If both bases are in {1,-1} mod p and at least one is -1, choose two distinct grid points with w=-1 mod p and a grid point with w=1 mod p (M,N>=8 guarantees these). The first two h-values have positive valuations and the last has a negative valuation. Primitivization cannot remove p from the sum of the first two.

If q=r=1 mod p (congruence, not equality), put h0=min(v_p(q-1),v_p(r-1)). Every numerator AND denominator factor is divisible by p^h0, because their exponents are positive integers. The boxes have equal cardinality. If all numerator valuations were exactly h0, the net valuation would be nonpositive. Hence some numerator has valuation >h0. Set alpha=(q-1)/p^h0 mod p and beta=(r-1)/p^h0 mod p; they are not both zero. For that numerator s alpha+t beta=0 mod p. Vary the corresponding coordinate of a decomposition to make i alpha+j beta nonzero. The complementary digit is its negative, distinct since p is odd, so the two w's are distinct and each v_p(w-1)=h0. Both h-values have valuation -h0 and their sum has larger valuation. Scaling to the primitive set subtracts a minimum at most -h0 and leaves a p-divisible edge.

Thus every positive contribution comes from one of the k actual edge primes, or p=2. The sum of the positive contributions is at least log P. The lower and upper bounds above imply (k+1) C L(1+log K)>=(3/32)MN L, proving the theorem. Multiplicative independence gives |A|=MN because the Cayley map is injective.

## Exact controls and next scope

replay.py directly builds primitive integer vertices, factors the translated numerator and denominator products termwise and checks each odd prime of positive net valuation against an actual off-diagonal edge by complementary residues. Twelve exact controls passed (64 to 192 vertices, including unequal exponents and bases with equal or opposite small-prime residues). These controls are not an independent general mathematical proof or a substitute for the written argument. The written argument was checked case-by-case against the prior lattice proof and the denominator change. It has not undergone a separate external review.

The obstruction is a substantive restriction, not the requested positive construction. The remaining constructive route should leave full rank-two integer exponent grids, e.g. non-geometric product sets of growing rank or genuinely rational bases with cancellation, and seek a family with actual o(n/log n) edge primes. Do not repeat the old balanced-grid sweep. No six-square work was attempted under the competing MO511399 handoff.
