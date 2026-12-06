# The other split vertex on 110 two-by-four record classes

Each of the 110 published \(\mathbb Z/2\times\mathbb Z/4\) record entries has exactly one additional rational isomorphism class with full rational two-torsion. Each additional vertex has rational torsion \(\mathbb Z/2\times\mathbb Z/2\). Let \(H\) be the supplied independent source subgroup augmented by its rational torsion. On the other vertex we computed a basis for the entire rational inverse image of \(H\) under the dual two-isogeny. Of the 110 direct free image groups, 88 admit additional rational halves modulo torsion.

| Relative free index | Source entries |
| ---: | ---: |
| 1 | 22 |
| 2 | 42 |
| 4 | 24 |
| 8 | 16 |
| 16 | 3 |
| 32 | 3 |

The input consists of the same 801 published independent generators as [the source-origin search](../TwoByFourRecordOrigins.md). This calculation analyzes the other vertex, including free division points and every rational torsion point. The result concerns the inverse image of the supplied subgroup; it does not assume a basis of the full source Mordell–Weil group.

## Completeness of the graph

The rational point of order four produces two successive nonbacktracking two-isogenies. The source and intermediate curves both have full rational two-torsion. By prepending the dual of a different source two-kernel one obtains a rational cyclic eight-isogeny on a two-neighbor. Any odd prime isogeny could be transported to that neighbor, giving the excluded degree \(8\ell\). Between split vertices the real middle root gives a nonsplit quotient and each nonsplit vertex has only its dual rational two-kernel. Thus following the split extreme-root quotients exhausts the connected split graph. No four split vertices can occur in one chain, by the forbidden cyclic degree 32. These arguments and the exact split-quotient map and isomorphism test are given in [RecordIsogenyDescent.md](RecordIsogenyDescent.md).

The verifier performs the graph calculation separately on all 110 source curves. In each case it terminates at two vertices. At the additional vertex it exhausts rational halves through order eight by square roots of the ordered root differences and recovers four torsion points. The rational torsion theorem bounds possible two-primary orders here, and the degree argument excludes odd torsion.

## Complete Kummer test without integer factorization

Write the target model as \(y^2=\prod_i(x-e_i)\) with distinct integral roots. For a point \(P=(X/Z^2,Y/Z^3)\) in reduced weighted coordinates, take its three Kummer components in \(\mathbb Q^*/\mathbb Q^{*2}\). Use \(X-e_i Z^2\), substituting \((e_i-e_j)(e_i-e_k)\) in the vanishing component of \((e_i,0)\) and \(1\) at infinity. Each component is a homomorphism. Evaluating the chord polynomial at \(e_i\) shows that its product on three collinear points is a square. The exceptional component at \((e_i,0)\) follows from \(y^2/(x-e_i)\to(e_i-e_j)(e_i-e_k)\). The simultaneous kernel consists of the doubles, by the explicit halving formula in the companion paper.

For each of the three components, form its signed integers on the supplied generator images and on all target torsion points. Start with the distinct absolute values greater than one. Whenever \(g=\gcd(A,B)>1\) for distinct entries, replace the pair by \(g,A/g,B/g\), deduplicate, and omit ones. The product of the distinct entries decreases, proving termination. Every original integer is then a sign times a product of powers of pairwise coprime basis integers. For each basis integer that is not a square, an odd valuation at some prime detects the exponent parity. Pairwise coprimality keeps that prime away from every other entry. Thus the sign and the parity at each nonsquare basis integer give an exact squareclass vector without factoring the inputs.

Let \(\phi:E\to E'\) be the quotient, \(\psi\) its dual and \(G_i\) the supplied independent source points. A binary word \(a\) has a target free half precisely when the Kummer vector of \(\sum_i a_i\phi(G_i)\) equals the vector of some target torsion point \(T\). The program takes every binary word and compares its vector with the full torsion image. It obtains a reduced basis for this subspace over \(\mathbb F_2\). Each reduced basis word is then evaluated under the actual rational group law, translated by a corresponding \(T\), halved by the explicit three-square-root formula, and checked by doubling. The pivots and original nonpivots give the new generators. In fact \(2V=\sum_i a_i\phi(G_i)+T\) entails \(\psi(V)-\sum_i a_iG_i\) is torsion. Conversely every point in the rational dual preimage produces such a relation upon doubling. The index is \(2^{\dim}\) of the binary division subspace.

The same Kummer calculation was cross-checked against direct exhaustive rational halving on all 68 previously certified targets along the 34 two-by-eight isogeny paths. The index and reduced binary basis matched in every comparison.

~~~sh
node verify-two-by-four-quotient-descent.mjs
~~~

The certificate records the target roots, the rational enlarged free generators, the index and its reduced binary directions for each source. The verifier reads the original record table hashes and credits from the earlier source packet and accepts a local HTML directory as an optional argument. The quotient calculations and the gcd-free Kummer verifier are W100 contributions to the W122 project.
