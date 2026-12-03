# Rational divisor traces and residue coverage

Let d≥3. Write M=∏rᵢ for distinct rational primes and A={u+M/u : u∣M}. Two divisors give the same integer precisely when they are equal or their product is M, since (u−v)(uv−M)=0 after clearing denominators. Thus n=2^(d−1). An odd prime p∤M belongs to the support of the restricted pair sums of A if and only if

    ∏ rᵢ^εᵢ = −1 mod p

for some signed word ε∈{−1,0,1}ᵈ with nonempty proper support. Indeed write u=gx,v=gy, M=gxyh, where g,x,y,h are pairwise coprime. The two trace values are distinct just when xy>1 and gh>1. Their sum is (x+y)(g+h). Conversely an arbitrary word of proper nonempty support gives x,y by its two signs, with a nonempty complementary set of prime factors available to form g,h. This proves both directions.

## Random unit residues give exponentially small miss probability

Let G be a cyclic group of even order m with involution b. Choose d generators Xᵢ independently uniformly from G, without any assumption that they individually generate G. Let T=3ᵈ−2ᵈ−1 count the words of nonempty proper support, and N count those with ∏Xᵢ^εᵢ=b. Then

    E[N]=T/m,
    Var[N] ≤ 2T/m + 5ᵈ/m²,
    Pr[N=0] ≤ 2m/T + 5ᵈ/T².

Each individual word is uniform because a nonzero entry is ±1. If two words have distinct nonempty supports, their linear map on a pair of varying coordinates has a 2-by-2 minor of determinant ±1. Select a coordinate in their symmetric difference and a coordinate in the support of the other word. This gives independent uniform outputs. For words on the same support which are neither equal nor opposite there is a minor of determinant ±2. Condition on all other coordinates. One can solve the first equation for one varying variable and then the second gives at most two choices for the other one. Thus the simultaneous probability is ≤2/m². Equal and opposite words give ≤2T ordered exceptional pairs with probability 1/m. There are at most ∑ₛ binom(d,s)4ˢ=5ᵈ ordered pairs on a common support. Summing covariance upper bounds proves the variance claim. Chebyshev gives the last inequality.

For any fixed 1<λ<3 and all odd p≤λᵈ, miss probability is O((λ/3)ᵈ+(5/9)ᵈ), uniformly for large d. At λ=2 this already gives actual supporting primes of the order n/log n with overwhelming probability. Any fixed 2<λ<3 gives exponentially more than the target comparison. A joint distribution on actual distinct rational primes for each fixed d follows by choosing independent uniform units mod L=∏_{3≤p≤λᵈ}p, followed by choosing distinct prime representatives in the assigned progressions via Dirichlet's theorem. CRT gives independent choices across these p. For each fixed modulus the same success probabilities occur as limits when sampling ordered tuples of distinct primes ≤H and letting H→∞, by the prime number theorem in arithmetic progressions. Linearity of expectation plus Markov gives a relative missed fraction tending to zero exponentially in probability as d→∞. This double limit makes no uniform assertion when the prime generators are required to be ≤poly(d).

## Exact symmetry of a residue multiset

For any odd p∤M and j≥1, let C(t) count subset products of the rᵢ congruent to t in G=(Z/pʲZ)×. Then C(t)=C(−t) for all t if and only if at least one rᵢ≡−1(mod pʲ). The reverse direction pairs the words by toggling that coordinate. For the forward implication choose a faithful character χ on the cyclic group G. The symmetry forces ∑C(t)χ(t)=0 since χ(−1)=−1. Factoring the sum as ∏ᵢ(1+χ(rᵢ)) proves the assertion by faithfulness. The same equivalence holds for the subcube after discarding generators.

This detects the exact equality case of the estimate

    ∑_{unordered opposite classes {t,−t}} (C(t)−C(−t))² ≥ 0.

The mere failure of equality only gives an integer discrepancy, inadequate for a linear saving on the high prime-power layers. Neither the exact-symmetry lemma nor the probabilistic argument excludes deliberately chosen generators in exceptional residue classes. For example, choosing all rᵢ≡1(mod L) avoids every odd prime p∣L. The resulting factors x+y can have arbitrarily large additional prime divisors. No upper bound on the number of these divisors, and no full proof or disproof of the Erdős asymptotic, follows here.
