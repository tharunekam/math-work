# The sparse alternative for the original Sun representations

Let S be a fixed finite set of odd primes. For q≥1 and a residue a, write C_S(X;q,a) for the number of **different inputs** n≤X, n≡a mod q, with at least one original representation n=p+F_s+F_t², p∈S, s,t≥2 and at least one Fibonacci value odd. Let P be a Fibonacci pair period modulo q divisible by 3. For p∈S let h_p be the number of ordered pairs of indices modulo P satisfying admissibility and p+F_s+F_t²≡a mod q. Then

    C_S(X;q,a) = (Σ_{p∈S}h_p)/(2P²(log φ)²) (log X)² + O_{q,S}(log X).

The number of inputs with two different such triples is O_S(log X), uniformly in the progression. The same leading term, with the same type of error, holds for the count of distinct input/prime incidences and for indexed triples. If every h_p vanishes then the count is exactly zero for all X. The assertions for S empty hold immediately.

## Recovery of the prime and both indices

Let K=max S. The companion [separated-shifts proof](positive-density-distinct-primes.md) shows that the distinct values from both axes F_s and F_t², starting at index 3, differ by a factor of at least 9/8, and the two axes are disjoint. Keep pairs whose two values exceed 16K and whose larger value M is strictly more than 16 times the smaller v. For every p∈S the input M+v+p belongs to [M,9M/8): both v and p are strictly smaller than M/16. These intervals are disjoint for different leaders, so equality of two inputs determines M and its axis. The smaller values then differ by at most K. Distinct possible smaller values, each exceeding 16K, have a gap greater than K by the same 9/8 bound. Thus they coincide. Subtraction recovers p, and the two indices follow from strict increase and disjointness of the axes.

For n≤X, both indices lie in intervals of length O(log X). The finitely many excluded initial indices or values ≤16K account for O_S(log X) pairs. Among the pairs satisfying the lower bounds, the ones with comparable sizes have F_t² in [F_s/16,16F_s]. For each s there are O(1) such t by geometric growth. Thus at most O_S(log X) triples are discarded over the whole range. Every input with two representations loses at least one triple under this operation. This proves the overlap bound, even between different specified primes.

For each p separately, Binet's formula gives side lengths (log X)/log φ+O(1) and (log X)/(2 log φ)+O(1) for the two untruncated axes. Each residue pair has its share 1/P² up to O_q(log X) lattice points. Restricting to F_s+F_t²+p≤X removes only O_S(log X) pairs: for large X a failed pair has at least one summand above X/3, and each geometric axis has O(1) values between X/3 and X. Sum over p and use recovery to count distinct inputs. The size O(log X) in the overlap statement is sometimes attained: for every t≥2 the input n=6+F_t² has distinct prime summands 3 and 5, using F₄=3 and F₂=1 respectively. This gives ≫log X such inputs whenever the fixed set includes these two primes and the progression is unrestricted.

## Complete alternative in every progression

Let h count the legal residue pairs for which gcd(a−F_s−F_t²,q)=1. If h>0, the [joint-exponent law](joint-exponent-distribution.md) gives positive lower density in the progression of inputs with more than b log n distinct primes in [n−n^α,n), whenever 0<α≤1 and b is smaller than the positive conditional first-moment coefficient times α². If h=0, every possible odd prime summand must divide q. Taking S to be the odd primes dividing q in the formula above gives the *full* count of represented integers in this case: it is either identically zero or asymptotic to the explicit positive constant times (log X)², with O_q(log X) error. Moreover all but O_q(log X) of the represented integers have exactly one admissible prime-and-index triple.

These are exhaustive conditions on a fixed progression. No progression contradicting the original conjecture is exhibited. The published fleet obstruction to covering all legal shifts with ≤35 odd prime factors implies h>0 for each such modulus and each input class (refine to parity modulo 2q when needed). The exact sparse asymptotic gives additional information if a modular obstruction exists. See [the pre-existing cover certificate](../compact-cover/ThirtySixLeastFactors.md).

## Finite comparison

For S={3,5,7,11,13}, the original indexed count through 10⁶⁰ is 183,585. There are 179,902 different inputs, of which 2,326 have at least two different primes from S. The residues 6 and 7 modulo 24 have respective total phase weights 126 and 120 over 24². At 10⁶⁰ the corresponding numbers of represented inputs are 8,856 and 8,412. The exact enumeration at four cutoffs is reproduced by `node finite-prime-census.cjs`; all Fibonacci arithmetic and indexing keys use integers of arbitrary precision.
