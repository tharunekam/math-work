# Eight-distance sets with at least seventeen distinct digits

Let a Euclidean set have a conjugation-stable place with residue F25, complex conjugation inducing Frobenius, and distinct residue sites in one normalized integral chart. If the set has at least seventeen sites and at most eight physical Euclidean distances, it belongs to a complete list of 26 shapes of size seventeen, five of size eighteen, and one of size nineteen, up to similarity. The eight squared lengths, up to scale, are 1,3,4,7,9,12,13,16. Precisely 9,12,13,16 are rare at each shape. Every shape has a physical triangular-lattice realization. No restriction on the number of hues in each residue norm and no exclusion of equilateral triangles is necessary.

In fact, if one nonzero residue norm has only one true hue, every set of 17, 18 or 19 distinct digits determines at least 10, 11 or 12 true distances respectively. These bounds need not be sharp. All four norms occur: for every nonzero displacement, the support and its translate intersect since both occupy more than half the residue plane. Therefore if the set determines at most eight lengths, the four banks each contain exactly two. Apply TRIANGULAR-CLASSIFICATION.md and TWO-PER-NORM-HEXAGON.md. The same reasoning on a seventeen-subset excludes a singleton bank globally when more than nineteen sites are present, and two-per-bank supports cannot contain twenty sites.

## Normalized coordinates

Choose a root zeta of zeta²-zeta+1=0 in the completion, lifted from F25 by Hensel. Conjugation interchanges zeta and 1-zeta and their difference is a unit. Thus the coefficients of any integral z=A+B*zeta are integral and fixed by conjugation, with residues in F5. The squared norm form is Q(x,y)=x²+xy+y². Normalize the alleged singleton length to actual squared length 1 by translating one endpoint of an edge in its bank to 0 and dividing by the difference to the other endpoint. In the normalized digits, all and only pairs of residue norm 1 belong to this bank. Up to the 25 translations and twelve dihedral symmetries, enumerate every possible support. Pick one occupied unit edge on each representative and renormalize its endpoints to the actual points 0,1. Digit renormalization divides by the unit edge's residue, so its inverse equals its conjugate. The symmetries only permute anchors or conjugate coordinates; the test applies to any chosen unit edge. Both anchors have identically zero errors.

Let x,y be the ordinary integer differences of the two digits, chosen with coordinates in {0,...,4}. Write e=v(5). If all coefficient errors have valuation at least e, divide each by 5 and let u_i,v_i in F5 be its residue corrections. On a unit edge, the exact equality of physical squared norm to 1 gives the linear equation
```
(2x+y)(u_i-u_j)+(x+2y)(v_i-v_j) = -(Q(x,y)-1)/5  in F5.
```
Every physical pair carries the observable code Q(x+5(u_i-u_j),y+5(v_i-v_j)) modulo 25. If an error has valuation strictly below e, divide all errors by a conjugation-fixed error of minimal positive valuation. At least one correction is nonzero. Multiples of 5 vanish at this earlier scale, so the displayed equation is homogeneous on the entire unit bank. Any pair has code (Q(x,y) mod 5, (2x+y)(u_i-u_j)+(x+2y)(v_i-v_j) mod 5). Expanding the norm proves both rules, since all products of two positive-valuation errors disappear after division and reduction. The observed code is determined by the genuine squared length. Distinct codes require distinct true lengths. This covers every absolute ramification degree.

## Exhaustive bounds

The coefficient matrix is reduced over F5 with the four anchor coordinates fixed. Enumerate every solution of the affine system in the first chart and every nonzero vector of the kernel in the earlier chart. Compute the distinct codes on all unordered pairs in each assignment. All nullspaces have dimension at most four.

| Sites | Literal supports | Support orbits | Ring assignments | Nonzero tangent assignments | Minimum observed codes |
|---:|---:|---:|---:|---:|---:|
|17|1,081,575|3,810|357|24,272|10|
|18|480,700|1,732|5|2,672|11|
|19|177,100|676|1|380|12|

Run `node one-true-hue.mjs`. The JSON records all dimension and minimum histograms and a witnessing correction for each code minimum. This is an ordinary classification backed by complete finite arithmetic. The thirty-two concrete canonical rare-count Lean sources are in TriangularChartModels.lean; the full chart exclusion is not yet kernel certified.
