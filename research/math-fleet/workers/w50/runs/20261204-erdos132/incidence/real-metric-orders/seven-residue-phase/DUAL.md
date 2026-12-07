# Two valuations at residue characteristic seven

**Theorem.** Let A be a finite set of at least five Euclidean plane sites. Identify the plane with C by orthonormal coordinates. Suppose a valuation v of a conjugation-stable field containing all displacements has residue characteristic 7. Assume that for every two nonzero displacements of the same Euclidean length their quotient is a v-unit with residue in the prime subfield F7. Then at least two distances have between one and |A| unordered realizations.

The proof uses the deepest one-grade argument in README.md, through the seven-site three-distance catalogue only. The post-deepest proof below is independent of the 8–16 site geometric catalogues and of the projective pole screen in POLES.md. Its arithmetic is reproduced by `node dual-seven.mjs`. The executable receipt does not assert an ordinary Lean verdict.

## Deepest normalization

Write w(z)=v(conj z), with values in the same ordered value group. Every equal-length phase has complex conjugate its reciprocal, so w also satisfies the equal-length unit and residue hypotheses. Assume for contradiction that only the diameter D is rare. The diameter is always rare on finite planar sets. The one-grade argument in README.md proves at each of v and w that its deepest occupied level has D alone, or has D and d=D/√3 witnessed by a four-site diamond. Here the second case means D actually occurs in the same grade as d. To recall the finite input: split a deepest level into single residue sites on an affine F7-line. An individual level bank can support at most two abundant colors (at most seven sites per local block). The at-most-three-distance rich blocks are the six-/seven-site public catalog cases, with a square excluded because its phase would give a primitive fourth root in F7. In a bank with one abundant color and D the short edges of a strict-surplus block contain the common equilateral pair making the diamond. The preliminary D-only analysis of the next level in README.md can be omitted here. 

If either valuation detects the diamond, take one side and the long diagonal from its actual sites, so their quotient is a unit times 1+ζ₆, up to sign and conjugation. The equilateral rotation ζ₆ has unit residue of order six in F7 and 1+ζ₆ and its conjugate are units (their product is 3). Equal-length comparisons are units at both valuations. Consequently both valuations put exactly the same physically measured lengths in the deepest level. Normalize by division by an actual displacement of length d in the diamond case, or D in the singleton-palette case. All old displacements then have v=w=0; all other displacements have v,w<0. Their squared norms also have negative v. The old squared norms are {1,3} or {1}. If the entire set had only old displacements, it would be an at-most-four-site old cluster. In particular there is a nonold edge.

## Intersection of the two residue partitions

Let a be the largest v on nonold displacements. Among all displacements with v=a let b be the largest w. Fix a displacement e attaining both. For the additive subgroup H of complex coordinates take the inverse image of F7×F7 under the two residue maps z↦(res(z/e),res(conj(z/e))) on the simultaneous domain v(z)≥a, w(z)≥b. Partition A by its translates. A nonempty part P has residue coordinates (x_i,y_i) relative to one chosen origin in P.

Two sites of P with the same first coordinate have v>a, so if distinct their pair is old, with both valuations zero. Two different first coordinates give v=a. If their second coordinates agreed, w>b would contradict the choice of b. Thus the subparts with equal first coordinate are precisely the old children. The two first-digit lists for these children form a partial permutation of F7. Off-diagonal child pairs have exactly the joint grade (a,b). This argument allows the two valuation filtrations to differ at every other grade.

Take the palette of **all** nonold lengths recorded in any P, of size k≥1. Any displacement realizing such a length is a unit phase multiple of its seed displacement in H; the two phase residues are in F7×. Thus it lies in H, still has (a,b), and contributes to an interchild pair in exactly one P. Conversely every interchild pair is counted. Global rarity failure gives
$$
  \sum_P E(P)=\sum_{t\,\mathrm{in\ palette}}m_A(t) > k|A|=k\sum_P |P|.
$$
Here E(P) counts all interchild unordered pairs. Choose P with E(P)>k|P|. Thus the number of different interchild radii measured *in this P* is at most B=floor((E(P)−1)/|P|).

## First two norm digits

Within a child all squared distances are 1 or 3, and there are at most four distinct sites (the equilateral or diamond classification from the deepest analysis). This size bound also follows from the stated two-distance classification; with one allowed length there are at most three sites. For three distinct child sites let X,Y,Z be their three squared distances. The determinant of their two displacement-coordinate rows (z,conj z), squared, is minus the doubled real Gram determinant
$$
  2XY+2YZ+2ZX-X^2-Y^2-Z^2 .
$$
For X,Y,Z in {1,3} this latter number is 3, 3, 11, or 27, all nonzero modulo 7. Thus the two-component residues of any three child sites are affinely independent. This calculation uses a common origin in the child to take residues of its relative coordinates. The two choices of centered origins used for different children need not agree.

Consider distinct children i,j. All cross squared norms divided by e·conj e have first residue h=(x_i−x_j)(y_i−y_j)∈F7×, so distinct h give disjoint physical palettes. Their next variation is as follows. Let L be the difference of chosen base sites in i and j and let u and v range over the respective old within-child offsets, including zero. Subtract |L|² from |L+u−v|². Divide by whichever of e or conj e has valuation min(a,b). The quadratic terms in u−v vanish upon reduction, while the two linear terms reduce to the difference of a single linear form on (res u,res conj u) and (res v,res conj v). At least one coefficient of this form is nonzero and all lie in the residue field. Consequently no projected level within either child contains three sites.

For sizes s,t let the projected sets have cardinalities p,q. There are s−p double levels in the first child and t−q in the second. The elementary prime-characteristic sumset bound in the residue field gives at least min(7,p+q−1) distinct differences. A difference supported by double levels on both sides contributes at least **two** actual cross squared values: if the four distances of two pairs of distinct sites all coincide, the two segments have the same midpoint and perpendicular directions. Subtracting the two equal square distances shows each segment's endpoints lie on the other's perpendicular bisector, proving the midpoint assertion. Their common squared cross distance is then (X+Y)/4 for old squared lengths X,Y∈{1,3}, which is 7-integral, contradicting the negative valuation of every nonold squared norm. This argument also applies when the double levels contain reflected old sites.

We therefore have the additional lower bound min(7,(s−p)+(t−q)−1) whenever both differences s−p and t−q are positive. Minimize their sum over ceil(s/2)≤p≤s and ceil(t/2)≤q≤t. The resulting symmetric lower bound on the number of different cross squared lengths between these two children is

|s against t|1|2|3|4|
|---|---:|---:|---:|---:|
|1|1|1|2|2|
|2|1|2|3|3|
|3|2|3|4|4|
|4|2|3|4|5|

For completeness, for nonempty finite U,V in the additive residue field, |U+V|≥min(7,|U|+|V|−1). Induct on |V|. If some translate V+c has nonempty proper intersection with U, replace U by U∪(V+c), V by V∩(U−c); their total size stays fixed, the new second set is smaller and the new sumset is contained in the old one. Otherwise each V+c meeting U lies in U. Then U is stabilized by V−V. If |V|≥2 its cardinality is at least 7, since any nonzero difference has order 7. Singleton V is immediate.

## Exact finite comparison

Any partial permutation extends to a permutation of all seven residues; give absent positions size zero. Independently changing affine coordinates on the two axes only multiplies every product by a common nonzero factor and permutes slopes by a common nonzero multiplier. The 5,040 full permutations split into seven orbits under these changes. For each permutation representative and each of the 5^7 assignments of sizes 0..4, let L(h) be the largest applicable pair lower bound in the table at product h. The physical budget is at least the sum of L(h).

Of 546,875 assignments, 545,251 have enough pairs for a nonempty abundant bank and 212,478 have capacity for at least six abundant lengths. The lower bound already exceeds the budget in all but the following 91 assignments. Each remaining assignment has exact equality, so a product with L(h)=1 yields a single physical length throughout that product.

|Budget B|Remaining after the product count|Contradictory first-digit slopes|Contradictory number on one line|
|---:|---:|---:|---:|
|1|69|69|0|
|3|14|7|7|
|4|8|8|0|

Here is the geometric justification for the last two columns. Choose a child with two sites u,v and put d=v−u. Every other child j joined by a product having L(h)=1 has all its sites on the perpendicular bisector of u,v. For any such site t write M=t−u. Exact equidistance gives M·conj d + conj M·d = |d|². The two left terms have grades a,b; the right has grade 0. Thus a=b and, on dividing by e and reducing, the ratio (y_j−y_i)/(x_j−x_i) is fixed for all such j. This checks the slope obstruction. Independently, if at least B+2 distinct children are thus joined, choose one site of each: there are at least B+1 different distances on this line by taking one endpoint and measuring all other sites, and all those pairs are interchild pairs. This contradicts a palette of at most B. Exact code checks these tests for all remaining profiles. There are no survivors and hence no rich P.

This proves the theorem. The older one-valuation pole screens remain independent finite checks. The new paired argument also works as a local lemma whenever the old child sizes are at most four, the normalized old squared norms are 7-integral with no residual collinear triple, the poles and the two unit-phase conditions hold, and a two-by-two equidistant cross fiber is impossible. The theorem does not assert that every planar configuration has such a valuation.
