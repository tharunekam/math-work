# At most eight hits on a high-characteristic odd-order grid

Keep the q×q grid and maximal-valuation primes from TORUS-FIBRES.md, q≥7. Define f_p as the multiplicative order of p modulo q. For each such prime p, f_p is 1 or 2. If

    p^(f_p) > 56^(q−1),

then p covers at most eight of the q² index pairs. The estimate is independent of its phase and its assigned shift residue.

## Lifting a finite incidence configuration

With a primitive q-th root ξ in the algebraic closure of F_p, choose the two q-index progressions as in the lifted-grid proof. Their multiplicative increments may be different primitive q-th roots. After an independent bijective reindexing of the two coordinates the resulting pairs are (x₀ ξ^i, y₀ ξ^j). Absorb the two phases into the coefficients of the Laurent equation. A hit is now a pair (i,j) for which

    a ξ^i + b ξ^(−i) + c ξ^j + d ξ^(−j) + e = 0

with a,b,c,d nonzero and ab≠cd. The original coefficients have ab/cd=−5(−1)^s, which guarantees this condition when p≥7.

Let Z be the set of all hits. Over K=Q(ζ_q), form the matrix whose row at (i,j)∈Z is (ζ_q^i,ζ_q^(−i),ζ_q^j,ζ_q^(−j),1). There is a prime ideal over p with reduction ζ_q↦ξ, with residue degree f_p. Every square minor of size k≤5 is an algebraic integer. In each complex embedding, its absolute value is at most k^(k/2)≤5^(5/2)<56 by the Hadamard bound. Therefore a nonzero minor has nonzero integer norm of absolute value less than 56^(q−1). If it vanished after reduction, its norm would be divisible by p^(f_p). Under the indicated inequality the ranks in characteristic zero and p are identical.

Choose a maximal pivot minor nonzero at p. Solving for the pivot variables gives a parametrization of the characteristic-zero kernel with coefficients integral at this prime. Its reduction parametrizes the entire reduced kernel, also after extending the residue field. The polynomial abcd(ab−cd) does not vanish identically on the reduced kernel, since the actual coefficients above give a nonzero value. Therefore it does not vanish identically on the characteristic-zero kernel either. The field K is infinite, so choose a vector in this kernel with abcd(ab−cd)≠0. The resulting Laurent curve

    F(X,Y)=aX+b/X+cY+d/Y+e=0

contains (ζ_q^i,ζ_q^j) for each (i,j)∈Z. All five coefficients lie in K, including e, which is allowed to vanish. The same Laurent-quadratic argument as in TORUS-FIBRES.md, viewed as a monic equation in Y with constant d/c, proves irreducibility from ab≠cd.

## Squaring the roots of unity

Because q is odd, σ(ζ_q)=ζ_q² defines an automorphism of K. Write a′=σ(a) and likewise for the other coefficients. Each of the lifted points also satisfies

    G(X,Y)=a′X²+b′/X²+c′Y²+d′/Y²+e′=0,

by applying σ to F(ζ_q^i,ζ_q^j)=0. We show that G is a nonzero rational function on the normalization of F. Suppose the contrary. The transformations X↦b/(aX) and Y↦d/(cY) are separate involutions of the irreducible curve. Subtracting the X transform of G from G implies a′/a²=b′/b², since X is a nonconstant function. The Y involution likewise gives c′/c²=d′/d². Write these two common ratios as k and l, respectively. Both are nonzero. With z=aX+b/X, the curve relation reads cY+d/Y=−e−z. Consequently

    G = k(z²−2ab) + l((z+e)²−2cd) + e′.

The function z is nonconstant. Identical vanishing thus forces k+l=0, followed by e=0 from the linear coefficient. Then e′=σ(e)=0, so the constant coefficient forces ab=cd, a contradiction.

On the normalization the coordinates X,Y have a simple zero or pole at each relevant corner of P¹×P¹ and no other zeros or poles. As noted in TORUS-FIBRES.md, the four corners are smooth, with both linear terms nonzero in corner coordinates. Every pole of G is therefore at one of these four corners, of order at most two. A nonzero rational function has equal total pole and zero degrees. It follows that at most eight distinct torus points on F can also annul G. This bounds the cardinality of Z, since distinct pairs (i,j) give distinct lifted points, and every affine point has a preimage on the normalization.

## Consequences for a hypothetical full cover

Let m be the number of maximal q-adic-valuation primes and let b count those with p^(f_p)≤56^(q−1). At any fixed first index, a prime hits at most two second indices by the quadratic torus equation. Thus each of the b exceptional primes hits at most 2q grid pairs. The remaining primes hit at most eight. Coverage therefore requires

    q² ≤ 8m + (2q−8)b.

In particular, if 2q^e−1>56^(q−1), every maximal-valuation prime p=2j q^e±1 is above the cutoff, and m≥ceil(q²/8). A minimal k-prime cover with q²>8k must have at least one p^(f_p)≤56^(q−1), and consequently 2q^e−1≤56^(q−1). This gives an explicit upper bound on the exponent e for each such q, independent of the maximum prime allowed in the cover.

The threshold is sufficient and can be very large. This argument is a paper derivation for full-period index fibres. It does not assert that any covering prime configuration or counterexample exists.
