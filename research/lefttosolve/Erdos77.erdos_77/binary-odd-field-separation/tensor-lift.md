# Tensor lifting in the Walsh cut

The simultaneous rank constant from the main note increases when the row labels have many distinct short subset sums. Write z_j for the unique z in (0,1) such that

    integral from 0 to z of dx/(1−x^j) = 1.

For rank at most 2k in characteristic two and n=(1−o(1))(k/e)2^(k/2), one can require rank at least (z₃/2−o(1))n for all odd-characteristic and characteristic-zero fits. More generally every fixed γ<1/2 can replace z₃/2 at the cost of a binary fitting rank at most C_γ k. The same graphs contain no monochromatic k-clique. The constant 1/2 is the maximum dimension fraction certifiable by a single square disjoint cut.

## A finite flat-occupancy lemma

Keep t distinct labels x₁,...,x_t in a binary vector space W. For some j≥1 let q_j be the number of distinct sums of j-element subsets of these labels. Choose one representative subset for each sum. Map the Walsh column v_y to the q_j chosen degree-j squarefree monomial coordinates in its entries. Their values are exactly the distinct characters indexed by those subset sums, since signs multiply. Thus the resulting columns span the entire q_j-dimensional space over every field of characteristic other than two by character orthogonality. Translations act on this new representation by invertible diagonal signs.

If the original column v_y lies in a d-dimensional subspace U, write it as a linear combination of a fixed basis of U with d coefficients. Each selected monomial coordinate becomes a homogeneous polynomial of degree j in these coefficients. Grouping terms by the coefficient monomials shows that the lifted columns lie in a subspace of dimension at most binom(d+j−1,j). This argument uses no division by j! and works also when the odd characteristic divides j!. The translation-of-a-basis argument now gives the exact bound

    Pr_y(v_y∈U) ≤ min(1, binom(d+j−1,j)/q_j).

For d=0 and j>0 this reads zero when the evaluated original column is nonzero, as it is for t>0.

## Random rows, rank growth and the set of all odd primes

Choose the row vectors independently as in the main note. Distinct j-subsets of row indices have the same sum with probability 1/|W|, because their symmetric difference is a nonempty list of independent uniform vectors. Thus the expected number of colliding pairs is at most binom(t,j)^2/(2|W|). The number of lost distinct labels is no more than the number of collisions. Whenever t^j/|W|→0 for fixed j, Markov gives q_j≥(1−o(1))binom(t,j) with probability tending to one. For the choices below duplicate row labels also have probability o(1). Fix such a set of rows. For ranks d≤zt with fixed z<1 the occupancy bound is at most (d/t)^j+o(1) uniformly in d, since j is fixed.

Sample columns successively and let τ be the number needed to reach rank floor(zt). After rank d is reached, successive independent labels have a probability of leaving the current subspace at least 1−(d/t)^j−o(1). The waiting time is geometric conditional on that subspace: until a success it does not change. Summing its expected values, and using a Riemann sum with denominator bounded away from zero, gives

    E τ / t ≤ integral from 0 to z of dx/(1−x^j) + o(1).

Fix z<z_j, and then fix ρ strictly between this integral and one. For all large t, Pr(τ≤t)≥1−ρ by Markov. Thus the rank after t columns is at least floor(zt) with a fixed positive probability independent of the field and the chosen rows. Its bounded-differences upper tail forces its expectation to be at least zt−O_ρ(sqrt t). Its lower tail then gives, for each fixed η>0, failure probability at most exp(−c_η t) for the rank threshold (z−η)t. The constants are uniform in the coefficient field. The same union over small primes and determinant argument for large primes from the main note now apply. Letting z approach z_j proves the z_j coefficient in the asymptotic lower bound.

For j=3 take 2m=2k. The t≈k 2^(k/2)/(2e) rows satisfy t³/2^(2k)→0. For any fixed j≥4 choose the even binary dimension 2m at least (j/2)k+(j+2)log₂ k. Then t^j/2^(2m)→0 and m≥k; the Gram-count upper bound of the main note still applies. The near-half statement follows because z_j→1: for each z<1 the integrand converges uniformly to one on [0,z] as j→∞. This construction with an enlarged binary dimension delivers all odd-field conclusions simultaneously with the same avoidance order. It is a probabilistic existence statement, not a deterministic polynomial-time Ramsey construction.
