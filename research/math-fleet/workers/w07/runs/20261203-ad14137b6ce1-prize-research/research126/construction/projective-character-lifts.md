# Two arithmetic lifts of the projective-plane model

Fix an odd prime q≥5 and put B={−(q−1)/2,…,(q−1)/2}². Choose exactly one integer representative from each nonzero pair {v,−v} in B. Let s,t be multiplicatively independent positive rationals, and put z_v=s^{v₁}t^{v₂}. For positive transformed values one can, and in this note may, choose each representative so z_v>1. This sign choice preserves all the point classes and all the density conclusions below. The n=(q²−1)/2 resulting z-values are distinct.

The first collection in the abstract signed-laminar example assigns one label per projective functional L on F_q² and uses nonzero value pairs {a,−a}. Distinct primes p_L≡1 mod q have q-th roots of unity ζ_L of exact order q, also modulo any fixed power p_L^j. By the Chinese remainder theorem one can choose integer s,t satisfying

    s ≡ ζ_L^{L(1,0)},   t ≡ ζ_L^{L(0,1)}   (mod p_L^j)

for every L. Multiplicative independence can be forced with two auxiliary primes, one assigned valuation one on s and zero on t, and the other the reverse. Thus z_v≡ζ_L^{L(v)}. Both maps

    F(z)=z−z^{-1},             G(z)=(z−1)/(z+1)

send inversion to negation. They are injective on the q-th roots modulo p_L: for F, equal images imply equal arguments or zw=−1, the latter impossible for odd q; for G this follows by cross multiplication in odd characteristic. Nontrivial q-th roots have images nonzero. Consequently both transformations realize the prescribed equal/opposite relations on the nonzero fibers, to arbitrarily high assigned prime-power depth. The following shows why neither produces the requested small prime support. It applies to arbitrary positive rational s,t, independently of the chosen CRT realization.

**Trace lift.** Every common integral scaling of the positive F(z_v) has at least c n distinct supporting primes for an absolute c>0. Keep only the representatives with both integer coordinates even. This still has order q² elements in a rank-two exponent box of volume O(q²). By the dense multiplicative-box theorem in this folder, at least c' q² primes divide some primitive sum of two of these z-values. Discard the prime 2. For an odd remaining p choose such z,w. Write v for the p-adic valuation. Then v(z)=v(w) and z/w≡−1 mod p in the p-adic units.

* If v(z)=v(w)>0, then F(z)=−z^{-1}(1−z²); the parenthesized factors are both 1 mod p. If v(z)=v(w)<0, use F(z)=z(1−z^{-2}). In either case F(z)/F(w) is a unit congruent to −1. The prime divides the primitive transformed pair sum.
* If both z,w are units and their residues are outside {1,−1}, then F(z),F(w) are opposite nonzero residues because F is odd under replacing z by −z. Again the prime divides the primitive sum.
* Otherwise z,w have the two opposite residues 1 and −1, so F(z),F(w) both have positive valuation. They retain p in their sum after every rational common scaling making all F-values integers, provided at least one other F-value has valuation ≤0. If all F-values had positive valuation, the two axis representatives ±(1,0) and ±(0,1) show that s,t are units with residues in {1,−1}. (For a nonunit u, v(F(u))=−|v(u)|; for a unit u its reduction vanishes exactly at u=±1.) Every z with even coordinates then has residue 1, contradicting the chosen pair of opposite unit residues.

This accounts for all primes supplied by the box theorem. Its connection with exact factorization is F(z)+F(w)=(z+w)(zw−1)/(zw).

**Cayley lift.** Every common integral scaling of the positive G(z_v) also has at least c n supporting primes. Adjoin the exponent 0 *only to the parameter box*, whose cardinality and volume are still comparable to q². The anchored proof of the dense multiplicative-box theorem, with the reference z=1, gives ≥c'q² distinct primes dividing some primitive 1+z_v. There is no short-side slicing here since both sides grow with q. For odd such p the value z_v is a p-adic unit of residue −1, so G(z_v) has negative valuation. In the first coordinate direction consider the vertices representing ±(1,0) and ±(2,0). At least one G-value is p-adically integral: if s is a nonunit both are units, whereas if s is a unit then its residue and its square cannot both equal −1. Inversion does not change whether the residue is −1. The second axis supplies a second, distinct integral G-value. Any rational factor making every G-value integral must have positive p-valuation to clear the denominator at z_v. The two integral G-values therefore both become divisible by p after scaling, proving that p supports their sum.

These arguments concern the concrete two-generator multiplicative lifts. They neither realize all three collections nor exclude other lifts of the abstract projective configuration. Taking norms of algebraic-integer entries separately does not preserve their pair sums in general, and no simultaneous positive rational specialization controlling all cofactors has been obtained.

## The constant-weight-per-label version has no exact scalar realization

The following elementary argument allows arbitrary positive scalar coefficients, so primality is irrelevant. Suppose n=(q+1)t distinct positive integer outputs are split into q+1 disjoint groups A_U of t=(q−1)/2 members. Assume there is a common list P of at most q+1=2t+2 positive values and a positive scalar B_UV for every pair of distinct groups, such that

    A_U + A_V ⊂ B_UV P.

This is exactly the intergroup shape when each first-collection prime label contributes one fixed prime power, the second collection supplies just group-dependent factors, and there are no further edge-dependent factors. For t>6 it is impossible.

Indeed |A_U+A_V|≥2t−1 by ordering the two summand sets, and it is at most 2t+2 by the hypothesis. Write d_U for the gcd of all differences in A_U. If A_V occupies h≥2 residues modulo d_U, decompose it into its h classes. Their sumsets with A_U are disjoint and have aggregate cardinality at least h(t−1)+t≥3t−2>2t+2. Consequently A_V occupies only one residue class modulo d_U, so d_U divides d_V. By symmetry all d_U equal one positive integer d.

For each pair of groups, the normalized sumset (A_U+A_V)/B_UV is contained in P and misses at most three values of P. For any two group pairs, intersection of the two normalized sumsets removes at most three values from each. Removing at most three integers from a raw sumset A_U+A_V preserves the additive subgroup generated by all its differences, namely dZ: for each x,x' in A_U choose y in A_V such that both x+y and x'+y survive. At most six choices of y are forbidden, and t>6. Hence the remaining differences include each x−x', while all were divisible by d. The common normalized intersection therefore has difference subgroup (d/B_UV)Z for either pair. Equality of such subgroups of R with positive generators implies that all intergroup scalars B_UV coincide. Fixing a single vertex x now gives n−t distinct sums with vertices in the other groups, all constrained to a common list of size at most 2t+2, a contradiction.

Weights that vary with the individual nonzero fiber of a functional, extra factors from common vertex valuations, and edge-dependent cofactors evade this argument. It rules out an exact lift with only the displayed scalar factors, independently of how large those factors are.

## Exact integer reconstruction of first-layer CRT lifts

Let q be an odd prime and let the q+1 projective functionals L on F_q² have fixed representatives. Suppose one assigns pairwise coprime odd moduli m_L, all coprime to q, and odd residue functions g_L:F_q→Z/m_L with at least one nonzero value each. Suppose F:F_q²→Z is odd and F(v)≡g_L(L(v)) mod m_L for every v,L. These conditions are met by standard first-layer lifts with constant prescribed congruence depth for each label. Put M=∏_L m_L and H_L(a)=Σ_{v:L(v)=a}F(v).

For K≠L, each fiber L=a meets every K-fiber once, so H_L(a)≡Σ_b g_K(b)=0 mod m_K. Pairwise coprimality gives (M/m_L)|H_L(a). Meanwhile H_L(a)≡q g_L(a) mod m_L. Hence H_L(a) is nonzero for at least one a per L. Every fiber contains q points and therefore

    max_v |F(v)| ≥ M/(q min_L m_L) ≥ M^{1−1/(q+1)}/q.

The exact reconstruction formula is qF(v)=Σ_L H_L(L(v)). In this sum, each point different from v is counted exactly once, and v itself is counted q+1 times. The total sum of F is zero by oddness. Consequently every such CRT lift has the form

    F(v) = (1/q) Σ_L (M/m_L) h_L(L(v)),  with each h_L integer-valued.

For the positive scalar representatives, assume F does not vanish away from 0 and choose from each pair its positive value. Fix v attaining max F and pair it with all (q²−q)/2 representatives w outside the radial group of v. There are at most q such w for any one first label L annihilating v+w (a nonzero prescribed value of L on each vertex). Thus at least (q−1)/2 labels occur and one has m_L≤M^{2/(q−1)}. For the pair attached to this L, the positive sum has residual cofactor at least M^{1−1/(q+1)−2/(q−1)}/q after division by that designated congruence modulus. In particular explicit CRT choices cannot make *all* such residual cofactors uniformly small. The lower bound does not control their prime factors; other labels or unexpected extra valuation could still render them smooth.

This argument requires a common depth within each L, and no claims about the full problem follow from the reconstruction alone.
