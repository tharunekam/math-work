# Sixteen to nineteen points in the Eisenstein plane

Let K=Q(√−3) in its ordinary complex embedding. Every finite subset S of K in general position with |S| equal to 16, 17, 18 or 19 determines at least floor(|S|/2) positive Euclidean distances. The sixteen-site proof uses only known small planar bounds and an elementary incidence estimate. The eighteen-site proof additionally uses the independently audited five-site classification in `../theory/classify_k5_three.py` and Altman's theorem for convex sets.

## A three-class partition with separated distances

The ring of integers of K is O=Z[ρ] with ρ=(1+√−3)/2. Put π=√−3=2ρ−1. Multiplication by π has determinant N(π)=3 on the free abelian group O, so O/πO has exactly three elements and is the field F₃. Conjugation preserves the prime πO because it sends π to −π. Equivalently one can clear denominators, subtract a site, and repeatedly divide all site differences by π whenever they are all divisible by π. This ends for any site set with at least two sites: the integral norm of a fixed nonzero difference decreases by a factor of three at each division. Each step is a Euclidean similarity. The resulting integral sites occupy two or three residue classes, and a largest class has size at least ceil(|S|/3). Norms of differences within a class are divisible by three, whereas cross-class norms are rational integers nonzero modulo three. Indeed their nonzero residues and conjugates are units. This yields disjoint squared-distance palettes; denote their cardinalities by E and O respectively below, using O for a number only in the counting argument.

For any one class A of size a, put b=|S|−a and let k≤E be its number of distinct internal squared lengths. For a fixed apex and an unordered pair of different targets in A, call it an incidence when both targets are equidistant from the apex. Each of the binom(a,2) pairs permits at most two apices by general position. For a pin inside A, partition its a−1 other targets by distance. The number of equal pairs is at least the number of targets minus the number of occupied groups. The a internal pins thus contribute at least a(a−1−k). At most ak incidences remain for the b exterior pins. Each exterior pin sees a targets in at most O groups, giving

\[
 b(a-O)\le ak.                                                  \tag{1}
\]

Alternatively, over all exterior pins, let tᵢ be the sizes of their occupied distance groups. Their sum is ab and their squared sum is at most ab+2ak. There are at most bO groups. Cauchy–Schwarz gives O(b+2k)≥ab and hence

\[
 k+O\ge f_{a,b}(k):=k+\frac{ab}{b+2k}.                          \tag{2}
\]

## Sixteen sites

Suppose |S|=16 with E+O≤7. For its largest class we have 6≤a≤15. Every six planar sites use at least three internal lengths because the maximum planar two-distance set has five sites. Hence k≥3. For a=6, (1) with b=10 and O≤7−k would require 10(k−1)≤6k, or k≤5/2, a contradiction.

For 7≤a≤13, the function in (2) increases for k≥3: writing a=16−b, one has (b+6)²−2ab=3b²−20b+36>0. For 3≤b≤9, (16−b)b>4(b+6), so f_(a,b)(3)>7. For a=14 or 15 one has k≥6 since planar sets with at most five distances have at most twelve sites. With b=2 or 1 the corresponding f_(a,b)(6) is strictly larger than seven. All possible class sizes are excluded. Deleting one site from any seventeen-site set then gives eight distances as well.

This proof of the sixteen- and seventeen-site statements applies whenever the actual Euclidean configuration admits the described partition into two or three nonempty classes with disjoint within-class and cross-class squared-distance palettes. In particular it applies over a conjugation-invariant valued subfield of C admitting a conjugation-invariant finite place with residue field of size at most three. Divide by a difference of minimum valuation to obtain integral coordinates occupying at least two residues. The valuation of z conjugate(z) is 2v(z), so the required separation holds for the Euclidean squared norms. The proof uses no assumption about the action of conjugation on the residue field.

## Eighteen sites

Suppose |S|=18 with E+O≤8. Then 6≤a≤17. For a=9, the planar three-distance maximum is seven sites, so k≥4, and (2) gives f_(9,9)(4)=4+81/17>8. For 10≤a≤15 the planar four-distance maximum is nine sites, so k≥5. With 3≤b≤8 one has (18−b)b>3(b+10), hence f_(a,b)(5)>8. The function in (2) is increasing at and beyond the indicated lower bounds: for example (b+10)²−2(18−b)b=3b²−16b+100>0. For a=16 or 17, the K result already proved gives k≥8 and there is at least one cross distance. Thus all cases with a≥9 are excluded without any higher-cardinality classification.

For a=7 or 8, (1) with O≤8−k gives 11(k−1)≤7k or 10k≤8k respectively. Both contradict k≥3. Therefore the classes must be 6,6,6. For a=6 and b=12, (1) gives 12(k−2)≤6k, and its version with E gives E≤4 (use b(a−O)≤ak≤aE and O≤8−E). All three blocks require at least three distances.

If E=3, every six-site block is a general-position three-distance set in K. Every five-site subset is likewise three-distance since a K-set of five cannot have only two distances. The five-site classification identifies each as five vertices of a regular hexagon. Two different five-subsets overlap in four points; a common triple determines the circumcircle and a common vertex fixes the six regular-hexagon vertices on that circle. Thus each full block is a regular hexagon. Every exterior point sees its six vertices in at most five cross distances and lies on at least one of the hexagon's six reflection axes. All six vertices of the block already lie in this union. Six lines contain at most twelve sites of a general-position set, which contradicts |S|=18.

If E=4, then O≤4. For each six-site block there are at most thirty pair-apex incidences. Its six internal pins give at least six from their five targets in at most four groups; the twelve exterior pins give at least twenty-four from their six targets in at most four groups. All these inequalities must be equalities. Every internal pin therefore sees four distinct within-class distances and every exterior pin sees four distinct cross-class distances to that particular block. These are the full respective palettes, so whichever contains the diameter, every site is incident to the diameter. Any such site is an exposed hull vertex: the closed disk centered at its opposite endpoint with radius the diameter contains all sites, and its tangent at the given site touches the disk only there. The eighteen sites are in convex position. Altman's convex-polygon distance bound gives at least nine distances, another contradiction. A nineteen-site set contains an eighteen-site subset and consequently also determines at least nine distances.

The sixteen-site result rendered the dyadic 4+4+4+4 case unnecessary in K, at any coordinate scale. This proof concerns the stated field and cardinalities and does not settle the unrestricted real-plane conjecture.

## References

- P. Erdős and P. Fishburn, *Maximum planar sets that determine k distances*, Discrete Mathematics 160 (1996), 115–125, Theorem 1. https://doi.org/10.1016/0012-365X(95)00153-N
- E. Altman, *On a problem of P. Erdős*, American Mathematical Monthly 70 (1963), 148–157. https://doi.org/10.1080/00029890.1963.11990057
