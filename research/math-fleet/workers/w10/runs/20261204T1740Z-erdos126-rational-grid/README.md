# Erdős126: uniform rational-base translated-box obstruction

Research-only, not a root solution or a novelty claim. This extends the integer-base theorem at 93ba7ebdf1511c953e1775ec9446b7e74ddd93cd and uses the prior W10 lattice discrepancy and primitive-edge arguments from 921153073059e30f93e7e9902f610e92fd799224. New ingredients are the rational height comparison (rather than real logarithmic size), and rank-one local congruence lattices at primes dividing one or both rational bases.

## Theorem

Let q,r>1 be multiplicatively independent positive rational numbers, and let M,N>=128 be integers. For W={q^i r^j:1<=i<=M,1<=j<=N}, take the distinct rational values h(w)=(w+1)/(w-1), clear denominators and divide by the common gcd to obtain A. Write k for the number of primes dividing off-diagonal sums in A. Then

    k+1 >= c MN/(1+log max(M,N))

for an absolute constant c>0, uniformly even when q,r approach 1 or have shared numerator/denominator prime factors. Since |A|=MN, full rank-two rational power grids with both side lengths at least 128 cannot yield the requested little-o construction. No lower bound on arbitrary sets is asserted.

## Rational height and a small translated box

For a reduced positive rational w=A/B write H(w)=log max(A,B). On real exponent vectors (s,t) define

    T(s,t) = (|s log q+t log r| + sum_p |s v_p(q)+t v_p(r)| log p)/2.

Only finitely many primes appear. T is homogeneous and subadditive, and agrees with H(q^s r^t) for integer exponents by the product formula. In particular T(s,t)<=|s|H(q)+|t|H(r). Set L=M H(q)+N H(r) and K=max(M,N). If M H(q)>=L/2, compare anchors (M,N) and (floor(3M/2),N). By the triangle inequality their maximum T is at least floor(M/2)H(q)/2 >= M H(q)/6 >= L/12. If N H(r)>=L/2, use the analogous vertical pair. Thus at least one of the four anchors with s0 in {M,floor(3M/2)}, t0 in {N,floor(3N/2)} has T(s0,t0)>=L/12. Choose a maximum.

Put u=floor(M/64), v=floor(N/64). Use the numerator box I=[s0,s0+u] x [t0,t0+v] of integer pairs and denominator box J=[1,1+u] x [1,1+v]. Their cardinalities are equal, at least MN/4096. For paired points (s,t) in I and (a,b) in J, by translation, the triangle inequality gives T(s,t)>=L/12-L/64 and T(a,b)<=L/32 (as M,N>=128). Hence T(s,t)-T(a,b)>=L/32. Also s>a, t>b so q^s r^t>q^a r^b>1.

For w=A/B>1 reduced define D(w)=A-B (a positive integer). Its logarithm is H(w)+log(1-1/w). The last summand is increasing on w>1. Therefore the product

    P = product_(s,t in I) D(q^s r^t) / product_(a,b in J) D(q^a r^b)

satisfies log P >= MN L/(32*4096). This works despite arbitrarily small real log q and log r; comparing real logarithms alone would not control the heights or cancellation of common base primes.

## Local bound for every prime, including nonunit bases

For each prime p and level j>=1, define the subgroup of normalized integer exponent vectors (a/M,b/N) such that v_p(q^a r^b)=0 and q^a r^b=1 modulo p^j in the p-adic units. This is exactly the condition p^j divides D(q^a r^b) on either positive exponent box. The subgroup is a full rank-two lattice when both bases are p-units (finite-index kernel of a homomorphism to the units modulo p^j). When at least one base is not a p-unit it is rank one: first take the kernel of the nonzero integer valuation linear form on Z^2, then the finite-index kernel of its residue homomorphism. For any nonzero vector in either lattice, multiplicative independence guarantees q^a r^b != 1. Its reduced numerator and denominator differ by a nonzero integer divisible by p^j; the absolute difference is <= exp(T(a,b)) even if the rational is less than 1. Thus the shortest length lambda satisfies

    lambda >= 1/K,    lambda >= j log(p)/L.

In rank two, the prior plane lattice discrepancy lemma states that a closed rectangle of bounded diameter and perimeter has lattice point count differing from its area divided by the covolume by O(1+1/lambda), uniformly. Recall the proof: take a shortest primitive vector, reduce a complementary basis vector along it, and the perpendicular row spacing delta is >= sqrt(3)lambda/2. The number of intersecting rows is O(1+1/delta); count equally spaced points per row with O(1) error. The chord-length function of a rectangle has bounded total variation (including jumps at boundary rows), so its equally spaced Riemann sum divided by delta differs from the normalized area by O(1). Dividing the chord sum error by lambda gives O(1/lambda). For translated equal boxes their area terms cancel. In rank one, each bounded box intersects a line in a segment of bounded length and the individual count is O(1+1/lambda). The same net estimate follows without an area comparison. All boxes here are scaled by M,N in the two coordinates and have bounded diameter and perimeter.

No numerator level is positive if j log p>2L, since s<=1.5M+M/64, t<=1.5N+N/64 and D<=exp(T(s,t)). Deeper net contributions are nonpositive. The positive log contribution for p is therefore bounded by

    O(log p * sum_(1<=j<=2L/log p) (1+min(K,L/(j log p))))
      = O(L(1+log K)).

For the last equality put X=L/log p. The 1 terms sum to O(X); up to j<=X/K the min term sums to at most X. The remaining harmonic segment has upper-to-lower ratio at most O(K), also if X/K<1. Multiplication by log p gives the uniform bound. This includes primes dividing numerators or denominators of the bases: such primes cannot simply be discarded as in the old integer-base proof.

## Survival after primitive normalization

Fix odd p with positive net valuation in P. Some numerator (s,t) has D(q^s r^t) divisible by p. Its decompositions (s,t)=(i,j)+(i',j') into the original grid offer independently many consecutive choices in both coordinates. Put w=q^i r^j, w'=q^i' r^j'. Use

    h(w)+h(w') = 2(ww'-1)/((w-1)(w'-1)).

The primitive scaling has p-valuation -min_W v_p(h).

* Nonunit case: v_p(q^s r^t)=0. If either base is nonunit, vary its coordinate of a decomposition to make v_p(w) nonzero. Then v_p(w')=-v_p(w) is nonzero of the opposite sign, so the vertices are distinct. Both h-values have valuation zero, and v_p((w-1)(w'-1))=-|v_p(w)|. Since ww' is a unit congruent to 1, their sum has strictly positive valuation. The primitive scaling cannot remove p from that edge.
* Both bases units, not both in {1,-1} modulo p: choose a decomposition with w not in {1,-1} by varying consecutive indices (otherwise their ratios force both bases to be signs). Its complement w'=w^(-1) modulo p differs, both h-values are units and their sum is divisible by p.
* Both bases signs, at least one -1: take two distinct grid elements congruent to -1 and an element congruent to 1, possible by parity choices. The first two h-values have positive valuations and the last negative; primitivization preserves p on their edge.
* Both bases 1 modulo p: let j0=min(v_p(q-1),v_p(r-1))>=1. All numerator and denominator D factors have valuation at least j0, since q,r are p-adic units. Equal cardinality and positive net valuation force one numerator with valuation >j0. The residues alpha=(q-1)/p^j0, beta=(r-1)/p^j0 modulo p are not both zero. That numerator has s alpha+t beta=0 modulo p. Vary a corresponding index to make i alpha+j beta nonzero. The complement has opposite first digit, distinct since p is odd. Both w-1 and w'-1 have valuation j0, while ww'-1 has larger valuation. Both h-values have valuation -j0. Their sum has valuation >-j0, so the primitive scaling leaves an edge divisible by p.

In all cases p occurs among the k actual edge primes; p=2 can be charged once. Summing positive net contributions bounds log P above by (k+1) O(L(1+log K)). Compare with the mass lower bound and cancel L>0. Multiplicative independence and injectivity of h give |A|=MN, completing the restricted-family proof.

## Exact controls

replay.py independently factors every comparison term for 12 small configurations (64 to 128 vertices) and checks each odd prime of positive net valuation against all actual primitive edge residues. The 125 positive-prime occurrences include all four survival cases, with deliberately chosen additional boxes testing the new nonunit case at p=3. Five larger configurations independently check the exact height mass inequality without factoring their comparison products, including bases near 1, shared factors, and highly unequal side lengths. Run python replay.py > REPLAY.json to regenerate the full receipt; the compact recorded receipt contains the source and full output digests. The small cases are tests of local survival, not claims to satisfy the theorem's M,N>=128 hypothesis. No Lean, official checker or independent external review was performed.

## Scope and constructive next step

This is another obstruction, not an upper-bound growth construction. The previous next-step suggestion of full rank-two rational grids with both bases >1 is now excluded, uniformly in their heights and aspect ratios if both lengths are at least 128. Arbitrary rational product sets, sparse exponent sets, bases on opposite sides of 1 with restricted positive products, bounded shorter side, rank >=3, and other identities remain outside this theorem. A positive solution still needs actual pair-sum prime counts o(n/log n) on all sufficiently large scales. Do not repeat full-grid sweeps. The new upstream PR192805 by another contributor contains only an explicit-witness reduction R3 and its H1 bridge, not H2 or the root; preserve @DiscoCharlie's reduction credit. No competing MO511399 work was undertaken.
