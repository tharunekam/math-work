# Third-distance incidences seen from the outer hull

Let A be a noncollinear planar n-set (n≥5), H its h extreme vertices, I=A∖H, D>d>e its three longest distances when defined. If D and d are followed by no second rare length, then

             n < 25h/3-2.

In particular any configuration with 3(n+2)≥25h has a second rare length. This strengthens the 38h bound by counting actual incidences, instead of paying the third-rank graph bound on a retained subset. The restriction below matters only above ten points, so the elementary two-anchor bound ensures e exists. If D or d supplies the second rare length already, no further argument is required.

Use Y⊆H for the a diameter endpoints, X=H∖Y, x=h−a, t for the d pairs within H, m for the number of diameters, and U for both the uncovered set in I and, in numerical formulas, its size u. The complement C=I∖U consists of all noncorners with a d neighbor. By strict convexity every such neighbor is in Y. Every noncorner lies in all closed radius-d disks about Y. The surplus bound for contacts of equal disks in [the preceding reduction](https://github.com/tharunekam/math-work/commit/8105e1ec3ac99ef6393c90cfda7c8644d17b6951) gives, if d occurs more than n times,

     u ≤ t+a-h-1.

Thus t>0 and d is the second-largest length on H.

**A hull pin sees at most two points of C at each common radius r≠d.** Suppose three distinct sites in C lie on the r-circle about a hull vertex p. Choose the middle site c in the angular order inside the hull tangent cone. Select its d-neighbor y∈Y. Since r≠d, y≠p. Its direction from p is in the same cone. The middle angular difference from the direction py is strictly smaller than one of the two outer differences, all in [0,π]. The cosine law makes that outer site strictly farther from y than c is. This contradicts the d disks containing I. Similarly every hull pin sees at most two Y sites at any radius r<D: use the diameter partner of the middle Y site, and the D bound on all of A. This latter [angular diameter lemma](https://github.com/tharunekam/math-work/blob/11b778da375cdb4ec1a7eea90537aa1e67338637/research/math-fleet/workers/w50/runs/20261204-erdos132/diameter-endpoints.md) applies at d and e.

Count all e-pairs.
* H to C contributes at most 2h by the new pin lemma.
* H to U contributes at most h+u. Every U site lies in all closed radius-e disks about H, as it is incident to neither D nor d anywhere. For the u sites the sum of positive excesses of contacts beyond one is at most h by the equal-disks boundary argument. If u≤1 the bound is immediate. If u≥2 their midpoint is strictly inside every disk, ensuring the intersection has interior.
* Inside I the e-pairs form a diameter graph whenever they exist. Assign each C site to one of its d-centers. In each of the at most a groups only the first and last sites in the angular order about the center can be I-diameter endpoints: any point of I lies in the hull angle at that center, and for a non-end there is a strictly farther group member. Thus all I diameters use at most 2a+u vertices and contribute at most 2a+u edges.
* Inside H, the e-pairs on Y contribute at most a by degree two. The pairs Y–X contribute at most 2x, again by the pin lemma. On X, D is absent; e is the largest or second-largest length if present. By the convex second-distance bound (or the diameter bound) there are at most 4x/3 pairs. The statement holds directly for x≤2.

Consequently the e multiplicity is at most

   2h +h+u+2a+u+a+10x/3
   =19h/3-a/3+2u
   ≤13h/3+5a/3+2t-2.

Two different estimates for t apply. The convex-polygon inequality m+2t≤3h, with 2m≥a, gives 2t≤3h−a/2. Within Y, d contributes at most a, between X and Y at most 2x, and within X it is a diameter when present and contributes at most x. Thus t≤a+3x=3h−2a. If 7a≤6h, the first bound gives e multiplicity at most 22h/3+7a/6−2≤25h/3−2. If 7a≥6h, the second gives at most 31h/3−7a/3−2≤25h/3−2. Under the one-rare hypothesis e must occur more than n times. This proves the claim.

The inequalities for convex polygons are those of [Vesztergombi, On the distribution of distances in finite sets in the plane](https://doi.org/10.1016/0012-365X(85)90162-1). The unrestricted triangular hull was settled at all sizes by [the separate three-corner argument](https://github.com/tharunekam/math-work/commit/ef09b011a8fe1574fdf48ca8b494263faa817af7). The general planar first conjunct is still open. This is a mathematical argument; the angular-and-incidence assembly has no whole native receipt.
