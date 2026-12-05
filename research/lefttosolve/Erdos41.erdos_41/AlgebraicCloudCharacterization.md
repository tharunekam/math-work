# Which integer sets admit a bounded-degree algebraic logarithm cover?

Consider polynomial loci in the nonzero elements of F_(q^h), given in any F_q-basis by a nonzero coordinate polynomial of degree at most D. Take primitive discrete logarithms, allow affine output multipliers including nonunits, and require assignments injective on each cloud. Let the positive integers h,D and the number of clouds be bounded independently of prefix length, but otherwise freely chosen for the given integer set.

An integer set admits such covers on all its finite prefixes if and only if it is contained in a finite union of finite sets and sets of the form

    { (c + m₁ p^(n₁) + … + m_k p^(n_k))/d : n_i≥0 } ∩ Z_≥0,

where p is prime, the integers m_i may have either sign, d>0 is relatively prime to p, and k is bounded for each set in the finite union. In the upper construction the coordinates' exponent indices may be restricted further in residue classes. The result concerns containment in fixed-complexity templates, not equality with the zero set of an individual recurrence.

## Necessity from recurrence zero sets

BoundedDegreeAlgebraicThreading.md converts a one-cloud prefix threading after stabilizing characteristic and monomial support into a positive-characteristic linear recurrence with finitely many distinct bases whose pairwise ratios have infinite order. Its zero set contains the integer exponents. The unbounded-characteristic subsequence is excluded for an infinite assignment by characteristic-zero Skolem–Mahler–Lech and Vandermonde. Finite colors and boundedly many nonunit phases restore finite unions and integer affine changes.

Derksen's Theorem 1.8 says that the zero set of a recurrence of order t in characteristic p is p-normal of order at most t−2. There are no infinite arithmetic progressions in the present zero set, again by Vandermonde. Apart from finitely many exceptions, its pieces therefore have the stated rational-sum form with powers of a fixed q₀=p^e, hence are contained in the displayed larger family with powers of p. The rational coefficients of an elementary p-nested set have denominators dividing q₀−1, which are coprime to p. See H. Derksen, Invent. Math. 168 (2007), 175–224, Definitions 1.5–1.7 and Theorem 1.8, https://doi.org/10.1007/s00222-006-0031-0.

## Sufficient fields and integer phases

It suffices to cover one rational-sum family. Choose an odd prime h>k, with h≥3, and E divisible by h such that d(p^h−1) divides P−1 for P=p^E. Split each n_i modulo E, writing n_i=r_i+E j_i and b_i=m_i p^(r_i). Each phase uses exponents

    a(j₁,…,j_k) = [c+Σ b_i P^(j_i)]/d.

If one such exponent is integral, so is a₀=(c+Σ b_i)/d and every exponent in that phase. To every finite prefix we restrict the phase to the required nonnegative integral values.

Take arbitrarily large q=p^s with s≡1 modulo E and put M=q^h−1. Then gcd(P−1,M)=p^h−1, which divides (P−1)/d. Choose an integer T solving

    (P−1)T ≡ (P−1)/d (mod M).

Its gcd with M divides (P−1)/d, a fixed number. The factorization of P^j−1 by P−1 gives (P^j−1)T≡(P^j−1)/d for every j. With w=a₀−TΣ b_i this proves the simultaneous congruence

    a(j₁,…,j_k)−w ≡ T Σ b_i P^(j_i) (mod M).

Choose a prime ℓ≠h dividing Φ_h(p)=1+p+…+p^(h−1). Such ℓ exists: h divides Φ_h(p) only if p≡1 mod h, and then its valuation is exactly one by binomial expansion (h is odd), while Φ_h(p)>h. The order of p modulo ℓ is h. As s≡1 mod E and h|E, ℓ divides Φ_h(q) and P−1. Choose e∈K=F_(q^h) whose coset modulo F_q× has order ℓ. Its degree is h because h is prime and it is outside F_q.

The line 1+eF_q has a point z=1+y of order M/g for g=gcd(T,M) when q is sufficiently large. The bounded-index Möbius/character estimate in BoundedBoseCoverCharacterization.md applies with (h−1)√q as Katz's bound and the same bounded g. Lift z to x^T for a primitive x in K× by the unit-lifting argument there. Here y∈eF_q×. Since ℓ|P−1, Frobenius gives z^(P^j)=1+y t_j with t_j∈F_q. Thus

    x^(a−w) = ∏_(i=1)^k (1+y t_(j_i))^(b_i).

All products are nonzero, including when some b_i is negative.

## A bounded coordinate polynomial for this rational image

The displayed points lie in the image of a rational map from k base-field variables to the h-dimensional coordinate space of K. (Here k is the integer number of independent exponents.) Its coordinate numerators and a common denominator have total degree bounded independently of q. For example, in any F_q-basis multiplication is bilinear. To invert 1+y t use the adjugate and determinant of its h-by-h multiplication matrix, whose entries have degree at most one in t. The determinant is nonzero at every t∈F_q because 1+y t never vanishes. Combining the fixed integer powers b_i gives a bound M₀ depending only on h and those powers.

For a positive L, the binomial(h+L,h) ambient coordinate monomials of total degree at most L, pulled back and multiplied by the common denominator to power L, are polynomials in k variables of total degree at most M₀L. Their vector-space dimension is at most binomial(k+M₀L,k). Since h>k, choose L independently of q with the first binomial larger. There is a nonzero linear dependence of the ambient monomial coefficients, giving an F_q-coordinate polynomial of degree at most L vanishing on the whole image. This is a nonzero formal polynomial; for arbitrarily large q it is also a proper locus. Multiplicative translation through x^w corresponds to an allowed affine shift of the exponent. There are at most E^k phases. Enlarge maxima over the finitely many families, or start with the same h>max k for all of them.

## Sharpness of the affine-flat exponent

For each k≥1 the O((log N)^k) bound for coherent logarithms of affine k-flats in BoundedDegreeAlgebraicThreading.md is attained. Use an odd prime h>k, ℓ≠h of order h as above and Q=p^E>k with h|E. For a cofinal sequence of q and a primitive x=1+y on the corresponding line, every exponent

    a=Q^(j₁)+…+Q^(j_k)

has x^a∈1+span_(F_q){y,y²,…,y^k}, an affine k-flat in K. The powers are linearly independent since y has degree h. Distinct exponent multisets give distinct integers because at most k<Q copies occupy any digit. Using indices up to floor(log_Q(N/k)) gives at least a constant times (log N)^k exponents below N. This sharpness example is about integer threading of the flat templates, not about B3 uniqueness for sums of k powers.
