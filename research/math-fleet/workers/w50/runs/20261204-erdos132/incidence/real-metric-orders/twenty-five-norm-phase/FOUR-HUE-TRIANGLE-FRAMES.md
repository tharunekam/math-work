# Four cross distances force a triangular lattice of centroids

Let two congruent short equilateral triangles at distinct first residue digits contribute at most four squared distances. Work in the stable-F25 normalized setting of this directory. Their relative frames differ by a multiple of 60 degrees and their centroid displacement is along a common median. Every pair of such triangles contributing to the same four-distance norm bank has the same centroid separation and the same orientation type (the two triangles are translates or half-turn translates).

## Exact two-body calculation

Run `node triangle-frame-constraints.mjs` on the W50 branch; the elimination routines are exported from `paired-rhombus-cross-spectra.mjs`. This parametrizes both frames with the rotation conic in coordinates with quadratic norm 3x²+y², and all nonzero leading residue displacement and relative-frame choices. It enumerates all partitions refining the necessary equalities among the first-order residue codes. Each equality of actual squared distances yields a projected linear row in the center displacement and the sine/cosine parameters. The polynomial minors exclude rotations except the listed rational multiples of 60 degrees. Substitution and reduction of the real center equations excludes inconsistent systems and center displacements integral at 5 in both coordinates. The remaining center equations are transported to the true centroid, accounting for the displacement of the triangle centroid from the normalized rhombus origin.

| Pair | Charts | Partitions within hue limit | Consistent partition spaces, summed over charts | Admissible center/frame classes counted in replay |
|---|---:|---:|---:|---:|
| triangle, triangle; four hues | 144 | 1 188 | 504 distinct spaces | 72 |
| triangle, short-edge rhombus; five hues | 144 | 19 416 | 720 | 120 |

For triangles the 72 surviving classes have precisely the three median equations y=0, 3x−y=0 and 3x+y=0, each occurring 24 times.

Normalize the physical circumradius to one. Write x for the signed displacement on the median. Its valuation is negative because the two original digits differ whereas the diameter of a triangle is infinitesimal in the residue metric relative to this displacement. Equal orientations give the four physical squared values

    x²,  x²+3,  x²+3+3x,  x²+3−3x

with multiplicities 3,2,2,2. Opposite orientations give

    (x−2)²,  x²+2x+4,  (x+1)²,  x²−x+1

with multiplicities 1,2,2,4 in that order. These four values are distinct. In each palette the closest pair in the valuation metric is uniquely L,L+3. All other pair differences have valuation v(x)<0, since their linear coefficients are 5-adic units. Read L by the ordinary real ordering within that pair. Let S be the sum of the other two values. Equal orientations force S=2(L+3), and opposite orientations give 2L−S=9x−3. If both held we would have x=−1/3, incompatible with v(x)<0. Thus the type is intrinsic to the four actual lengths in the bank. In the first case L gives |x|; in the second case 2L−S determines x, including sign. In particular, the number of edges at each of the four physical lengths is identical for every such triangle pair in the bank.

## Torus cycles

On any connected component of the residue graph of this bank, propagation from one triangle fixes the six physical directions of all centroid edges. They have common real length by the preceding observation. Their normalized residue vectors are the six distinct directions u, ζu, (ζ−1)u and their negatives, with ζ=3+j in F5[j]/(j²+2), up to complex conjugation and the initial choice of u. Reduction is injective on six directions. The physical displacement of each torus edge is therefore its triangular-lattice step in a single real basis, and every closed graph walk has zero total integer step. A walk with nonzero integer winding rules out four hues.

Run `node triangle-centroid-winding.mjs`. After affine semilinear normalization of the site set, the rows below count orbits on which at least one of the four norms has no winding cycle. A winding obstruction on a subset also obstructs every superset.

| Short triangle digits | All support orbits | Orbits retaining a candidate four-hue norm |
|---:|---:|---:|
|10|2817|2802|
|11|3818|3586|
|12|4454|3239|
|13|4454|1742|
|14|3818|542|
|15|2817|93|
|16|1776|10|
|17|956|0|
|18|433|0|

Every set of seventeen short-triangle digits therefore needs at least five physical hues in **each** norm, and at least twenty cross hues altogether.

## Five-hue triangle/rhombus incidence

The second elimination uses the three vertices of a short triangle against all four of the rhombus. All feasible frames again differ by multiples of 60 degrees. To bound the degree of a fixed rhombus, normalize to its own axes; for the rotated residue covector write U=aX+3bY and V=−bX+aY, with h=U²+3V². The five digits of a code below give the numbers of distinct physical hue slots in each successive leading tag modulo a cyclic tag shift. Each triangle/rhombus pair needs all five true hues. Its slot pattern must be the common pattern of the whole bank.

| h | Axial directions | Other directions |
|---:|---|---|
|1|02111, 01112|02021, 01202|
|4|01211, 01121|00122, 00221|
|2 or 3|none|11111|

Axial and nonaxial alternatives at a given h have disjoint cyclic patterns. For h=1,4 the two axial or four other directions are mutually exclusive. For h=2,3 only four directions survive. Consequently a rhombus has at most four short-triangle neighbor digits in any five-hue bank, counting any neighboring rhombus with a chosen short equilateral triangle. All figures are deterministic algebraic program grades under the stated local field and marked-shape hypotheses.
