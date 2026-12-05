# Complementary four-spaces and 357 ternary host moments

Let V be the seven-dimensional vector space over F₃. Assume the 109 three-dimensional vector hosts of a regular translation completion. Every nonshort projective point lies in exactly one vector host. The established multiplicity theorem gives d(s) ≡ 1 mod 3 for each short projective point as well. Thus the host multiplicity μ(p) is congruent to one at each of the 1,093 projective points. The following conditions apply to every completed host set in this family.

## The disjointness count

For a fixed four-dimensional vector space W, sum μ(p) over its 40 projective points. A host meeting W in positive dimension contributes 1, 4 or 13 projective points. These cardinalities all equal one modulo 3. Consequently the number of hosts meeting W is 40 ≡ 1 modulo 3. Since there are 109 hosts, the number disjoint from W is divisible by three.

Equivalently, in bases for H and W write the seven-by-seven determinant of their concatenation. Its square is one modulo three exactly for complementary subspaces. The sum of those squares over all hosts vanishes. This is a linear consequence of the full point-multiplicity equations. The 357 equations below encode all such four-space counts.

## Host signatures in ordinary ternary coordinates

For each exponent vector α in {0,1,2}⁷ with sum six, give H the coordinate Mα(H) = Σ p^α, summed over one representative of each of its 13 projective points. Degree six is even, so the signs of the representatives have no effect. For a full host set, interchanging the sums and substituting μ(p) ≡ 1 gives Σ_H Mα(H) = Σ_p p^α = 0. Indeed, double the projective sum to sum over all vectors. As every degree-six monomial in seven variables omits a variable, summation over that variable contributes a factor of three.

There are exactly 357 exponent vectors. Inclusion–exclusion on the seven coordinates gives C(12,6) − 7 C(9,6) + C(7,2) = 924 − 588 + 21.

To recover the W test from these moments, take three independent linear forms ℓ₁, ℓ₂, ℓ₃ vanishing on W. Sum (ℓ₁(p)ℓ₂(p)ℓ₃(p))² over the projective points of H. When H and W are complementary, the restriction of the three forms maps H bijectively to F₃³. Four projective points have all three coordinates nonzero. When H meets W, every vector with three nonzero coordinates has a fibre of size divisible by three. After passage to projective points, the count remains zero modulo three. The polynomial sum is therefore the desired disjointness indicator.

Expand the degree-six polynomial and reduce x³ to x in each coordinate. Terms whose degree drops have degree at most four and vanish on every three-dimensional vector host after summation. In fact an ordinary monomial in three parameters can contribute a nonzero sum over F₃³ only if every exponent is positive and even, requiring total degree at least six. The remaining terms are exactly of the types Mα. This proves the upper bound of 357 on the rank of the 925,771 by 925,771 disjointness matrix.

## A reproducible 357 by 357 lower bound

The accompanying JSON gives 357 ternary three-by-seven matrices, encoded one row per base-three integer with coordinate zero least significant. Use the same matrices both as bases for test hosts and as normal forms whose common kernels are four-spaces. Direct ternary Gaussian elimination gives determinant 2 for their disjointness matrix. Independently, the host-by-monomial matrix on these 357 hosts has determinant 2 with the lexicographic exponent order specified in the checker. These two invertible minors establish exact rank 357 and the equivalence of the moment conditions with all four-space tests. All 127,449 geometric incidences in the first minor are verified both by a three-by-three determinant and by counting physical projective host points.

The discovery program also computes the span of degree-two Plücker coordinate vectors for all three-spaces. Its dimension is 490. The pairing of this span with its dual Grassmannian evaluations has rank 357 and radical dimension 133. It generates the orbit span using a seven-cycle of the coordinate basis and an elementary transvection. Conjugating the transvection gives transvections along each edge of a directed seven-cycle. Their commutators give every elementary transvection and generate SL₇(F₃), which is transitive on three-spaces. Every retained orbit vector is processed under both generators. When span growth stops, its dimension is exact. The explicit ordinary-coordinate minors suffice for the rank proof above.

Peter Sin's Corollary 3 gives rank 1 + 357 for the matrix recording **nontrivial intersection** in these complementary dimensions. The constant term accounts for the one-dimensional trivial summand. The result here supplies concrete checks for the **disjointness** matrix and applies them to the host multiplicities of this design. See [The p-rank of the incidence matrix of intersecting linear subspaces](https://people.clas.ufl.edu/sin/files/intersect.pdf).

For a partial selection of hosts, the residue of its 357-coordinate signature prescribes the negative of the remaining hosts' signature. A partial selection with a nonzero residue can still extend. The recorded rank and determinants furnish necessary conditions and do not prove existence or nonexistence of the registered problem.
