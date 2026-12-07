# Robust maximality at lower relative rank overlap above one half

In the space of infinite increasing nonnegative integer B₃ rows, the following property is comeager. For every other ordinary B₃ set X,
```
liminf_N |X ∩ {a₁,…,a_N}| / N > 1/2   implies   X ⊂ A.
```
Thus every finite B₃ prefix extends to an infinite A with this property. The ambient space carries the usual prefix topology (an open cylinder specifies finitely many initial coordinates). The sparse gaps and dense peaks mentioned below can be imposed simultaneously. This is a qualitative generic statement about freely chosen rows; the bounded-diameter Singer-seed lemma gives a separate finite-scale obstruction.

## Independent pairs for one excluded site

Given a finite B₃ prefix F and a nonnegative integer n∉F, choose H>6 max(1, max_{a∈F}|a−n|) and large enough to put every new site above F. For as many i=1,…,L as desired append in their natural order
```
n+2H·10^i,    n+3H·10^i.
```
The combined row is B₃. After subtracting 3n in a hypothetical equality of triple sums, the old shifted sums on the two sides differ by a multiple of H of absolute value <H, hence agree exactly. The remaining high digits coincide coordinate by coordinate, because at most three copies of the digits 2 and 3 at any position sum to at most 9. For at most three factors the only coefficient with different multiplicity descriptions is 6=2+2+2=3+3. If that happens, the side with three 2s has no sites elsewhere, and the other side must have two 3s plus one old site. The old-site equality forces this site to be n, contrary to the choice of F. Without that ambiguity all new-site multisets agree, and equal old sums with equal lengths agree by B₃ of F. Empty old multisets and the empty seed obey the same reasoning.

Any B₃ set containing n can contain at most one site of each displayed pair. Indeed 3(n+2H·10^i)=2(n+3H·10^i)+n. If both belonged, this would be an equality of two distinct triples.

## Dense cylinders

For fixed n,k require either that n already belongs to the row, or that some finite prefix ends with such a batch, with L≥k and at most L/k earlier sites. This is open, and is dense by the preceding extension from any finite prefix. The space of infinite increasing B₃ sequences is a closed subspace of the product of countably many discrete copies of the naturals, hence completely metrizable. Every admissible finite prefix has infinite extensions, for instance by repeatedly appending a site greater than three times the previous maximum plus one. Baire's theorem gives the simultaneous property for all n,k. Equivalently one can start from any prefix and meet the countably many requirements in sequence.

If n∈X but n∉A, the rank at the end of each forcing batch is t+2L, t≤L/k. The overlap up to there is at most t+L, whose fraction tends to at most 1/2 as k→∞. This proves the assertion. One-half is the exact retention bound of this two-site gadget. An optimal threshold among all possible generic constructions is not asserted.

## Sparse troughs and dense peaks for the same generic rows

Another countable family of dense open requirements puts arbitrarily late subsequent entries above (N+1)^(N+1) immediately after N previous entries. Therefore at arbitrarily large physical X one has A(X)≤N and log(1+A(X))/log X tending to zero. Every B₃ set with lower relative overlap above one-half inherits the same troughs by containment.

The earlier [projective finite-prefix host extension](ProjectiveChartHostSampling.md) supplies arbitrarily late physical endpoints with A(X)/X^(1/3) at least 7^(−1/3)−ε inside every prescribed prefix cylinder. Impose these dense open requirements simultaneously for ε→0 and increasing endpoint thresholds. The same generic rows then have positive upper cubic density. A B₃ set X with lower relative overlap ρ>1/2 has upper cubic density at least ρ·7^(−1/3), since at every sufficiently large A-rank its retained fraction is at least ρ−ε. Thus the robust containment and divergent density behaviours can coexist.
