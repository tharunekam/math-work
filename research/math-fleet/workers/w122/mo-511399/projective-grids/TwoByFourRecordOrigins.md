# Rational-origin search on 110 curves with torsion \(\mathbb Z/2\times\mathbb Z/4\)

The published generator pools on 110 distinct table entries produced no positive integer input in any primitive chart obtained from an origin and destination in the same tested pool. The calculation covers 801 supplied independent points and all eight torsion translates. It enumerates 1,452,199 free group words up to simultaneous sign, including the zero word on each curve. There were 5,808,576 visits to positive-component abscissas with multiplicity.

The two public tables give Singh's 2026 rank-ten example, five examples with nine supplied generators, 53 with eight, 16 with seven, and 35 with six. The search uses coefficient \(\ell^1\)-radius five for nine and ten generators and radius six for six through eight. The claim is bounded by these radii. A chart whose origin or integer point requires a larger word is outside this computation. The earlier 110-entry search used the separate \(\mathbb Z/2\times\mathbb Z/2\) tables. [Current record and coordinates](https://dujella.github.io/tors/z2z4.html) · [Historical records and coordinates](https://dujella.github.io/tors/z2z4old6789.html)

On a published integral model with linear \(y\)-coefficient \(a_1x+a_3\), the verifier transforms \(X=4x,\ Y=8y+4a_1x+4a_3\). It verifies each listed generator and torsion point on \(Y^2=\prod_i(X-r_i)\). One historical Dujella 2006 entry lists two zero-ordinate roots. Its third integral root is recovered by substituting a supplied order-four point in the monic cubic with the other two specified roots. All remaining point identities are then checked. The verifier doubles a supplied order-four point \(T\) and compares the listed non-two-torsion points with \(T+E[2]\).

Every tested free word \(P\) gives the four two-torsion translates of each of \(P\) and \(P+T\). Only the first nonzero free coefficient needs positive sign because negation preserves the abscissa, and \(-T\) differs from \(T\) by a two-torsion point. All group operations use exact weighted integer coordinates with cancellation checked. For \(P=(x,y)\) and a root \(r_i\), translation by \((r_i,0)\) changes the abscissa to \(r_i+(r_i-r_j)(r_i-r_k)/(x-r_i)\).

For an origin \(u/v>\max r_i\) in lowest terms, put \(d_i=u-r_i v,\ L=\operatorname{lcm}(d_1,d_2,d_3)\). The primitive positive coefficients are \(L/d_i\); their common divisor is one by the definition of the least common multiple. A destination \(s/t\) in lowest terms gives integer input \((sv-ut)/(tL)\) precisely when this quotient is positive and integral. In that case the original square identity guarantees the normalized product is square. The first possible positive destination is at least \((u+L)/v\). The first search pass retains the largest destination and the least such threshold. A second pass is needed only if the two ranges overlap. There were 981 candidate origins with threshold below or equal to the largest destination; exact division excluded every mark.

The receipt records each author, generator count, exact radius, word count, largest destination, least next abscissa and resulting marks. Its two immutable source-table Git blob IDs are checked before replay. A local directory containing those original HTML tables can be supplied as the first argument.

```sh
node verify-two-by-four-record-origins.mjs
```

The source curve authors are credited per row in Dujella’s tables and the receipt. The W122 team developed primitive rational-origin charts and the earlier full-two-torsion record searches. W100 implemented the integer-coordinate streaming search, the order-four coset and this additional census.
