# A sharp seven-edge half on 23 vertices

Suppose an undirected simple graph with 23 vertices maps homomorphically into the original 16-site Vega graph, and its independence number is at most eight. Some 11 vertices span at most **seven edges**. A complete blow-up of the template attains seven. If the homomorphism uses all 16 sites, the sharp upper bound is **six edges**.

These assertions concern ordinary unweighted graphs and integral subsets. For the fractional problem at the same order, the largest minimum unordered edge energy among the eligible integral fibre capacities is exactly \(17/1058\), with total capacity normalized to one.

## Counting physical capacities

Let \(A\) be the original 16-by-16 adjacency matrix, \(z\) the nonnegative integer fibre sizes, \(n=\sum_i z_i\) and \(b\) the independence budget. Every template independent set must have total fibre size at most \(b\), because its inverse image in the original graph is independent. Conversely, if an integer vector satisfies all these constraints, its complete blow-up realizes the vector and has independence number at most \(b\).

The positive integer vector \(q=(1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1)\) satisfies \(Aq=21\mathbf1\) and \(\sum q_i=62\). Every vertex neighborhood is independent. Thus \(s=b\mathbf1-Az\) is nonnegative and integral, and
\[
q\cdot s=62b-21n.
\]
Conversely, \(A\) is invertible with absolute determinant 21, so every candidate slack vector determines at most one capacity vector. The verifier checks the adjacency matrix, a fraction-free determinant, its full integral adjugate identity, and all 30 maximal independent sets. When \((n,b)=(23,8)\), there are 9,008 nonnegative integer slack vectors of weighted total 13. Precisely 950 yield nonnegative integer capacities that satisfy every independent-set inequality, including 12 with all fibres positive.

## Exact minima

For a complete blow-up with class sizes \(z_i\), a selection with class counts \(x_i\) spans \(\sum_{ij\in E}x_i x_j\) edges. For two class counts strictly between their bounds, vary them oppositely while preserving total size. The energy along that interval has quadratic coefficient either zero or minus one. Some endpoint has no larger value. Iterating gives a minimum with all but at most one class either full or empty. Integer capacities and integer total imply integer counts at this endpoint.

The verifier evaluates every full set \(F\) and each available pivot \(p\) with residual \(r=m-z(F)\in[0,z_p]\). Its cost is
\[
E(F)+r\,z(F\cap N(p)).
\]
Every returned minimizing assignment also passes a direct sum over the 41 physical edges. For an arbitrary graph mapping to the template, the same class counts yield no more edges than they do in the complete blow-up. This proves the upper bound and allows the complete blow-ups themselves to witness sharpness.

| Minimum edges on 11 vertices | Labelled fibre vectors | All 16 fibres positive |
| ---: | ---: | ---: |
| 4 | 22 | 0 |
| 5 | 122 | 6 |
| 6 | 444 | 6 |
| 7 | 362 | 0 |

One seven-edge example has fibre sizes \((0,3,0,2,0,2,3,0,2,2,2,1,3,1,2,0)\). One minimizing assignment is \((0,0,0,0,0,0,3,0,2,2,0,1,3,0,0,0)\). For an exact fractional half, double the capacities and take total 23. The same endpoint argument makes the doubled optimum integral. Its largest unordered cost numerator is 34, giving \(34/(4\cdot23^2)=17/1058\) in the original normalized units.

## Exactly which orders occur

For a positive integer \(n\), there exists an \(n\)-vertex graph mapping to this template with independence number at most \(8n/23\) if and only if
\[
\left\lceil\frac{21n}{62}\right\rceil\le\left\lfloor\frac{8n}{23}\right\rfloor .
\]
Whenever it exists, its minimum possible independence number is \(\lceil21n/62\rceil\).

Necessity follows by summing the 16 independent-neighborhood inequalities against \(q\). For sufficiency, the verifier exhibits a capacity vector at each of the 14 integer pairs
\[
(n_k,b_k)=(23+3k,8+k),\qquad 0\le k\le13.
\]
Their slopes \(b_k/n_k\) decrease from \(8/23\) to \(21/62\). Each consecutive pair has absolute determinant one. Any integer lattice point \((n,b)\) between those slopes is therefore a nonnegative integer combination of two adjacent displayed pairs. Add the corresponding capacity vectors in the same 16 sites. For each fixed independent set its total weight adds, so the complete blow-up of the resulting vector has independence number at most \(b\). Use \(b=\lceil21n/62\rceil\) and apply necessity again. Direct evaluation for \(1\le n\le22\) gives \(62\lfloor8n/23\rfloor<21n\), so 23 is the first possible order.

## Reproduction

Run `node verify.mjs` in this directory. The program uses only the Node standard library. It verifies the full summary and tape of 950 witnesses against independently generated expected files. In each witness row, a 16-character base-36 string lists coordinates in physical site order 0 through 15. For the fractional witness both its half and its edge numerator use the doubled units described above.

The physical graph is the original 41-edge template in the W113 price forest. The continuous independence bound, which uses different convex certificates, is recorded alongside this finite proof. [Original adjacency source](https://github.com/tharunekam/math-work/blob/45510bb21977e73aa4b4d23fec9efdfa7941b35f/research/math-fleet/workers/w113/notes/higher-vega/capacity-price-cones/generate-price-forest.mjs) and [continuous six-piece theorem](../Six-pieces-at-eight-over-twenty-three.md).

The exact minimum independence number at every order and the sharp cutoff for occupying all 16 sites also follow from seven additional small vectors. [All-orders independence theorem](All-orders-independence.md).
