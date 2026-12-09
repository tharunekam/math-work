# Cardinality and the outer two distance levels when every local degree is at most three

Suppose a real planar configuration realizes at most eight distances, has at most four points on any circle, and has at most three neighbors at any fixed distance from any site. Its order is at most 21.

Every diameter endpoint is a vertex of the convex hull: a positive convex combination of other sites has strictly smaller squared distance to a fixed site than the maximum squared distance of those sites. The hull vertices form a strictly convex polygon. Altman's bound for distinct distances in convex position gives at most seventeen hull vertices. In fact there are at most fifteen: the extremal odd 17-gon is regular, and the extremal even 16-gon is regular or is a regular 17-gon with one vertex removed. Each possibility has five concyclic sites. The two equality classifications can be omitted if only the bound of 21 is needed. Source: P. Erdős and P. Fishburn, Maximum planar sets determining k distances, Discrete Mathematics 160 (1996), Lemmas 1 and 2, pp. 117–118. [Article, Lemma 2](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Erdos2.pdf#page=4).

If the order n exceeds 22, every site must be a diameter endpoint, because otherwise seven distances could account for at most 21 neighbors. This contradicts the hull bound. At n=22 there are at least five sites that are not diameter endpoints (in fact at least seven). At each such site the seven nondiameter distances must all occur exactly three times. Thus the sum of its squared distances to the whole board is the same for all these sites. For centroid G, expanding the squares gives
$
  \sum_{q\in S}\|p-q\|^2
  = n\|p-G\|^2 + \sum_{q\in S}\|q-G\|^2.
$
The sites with the same sum lie on one circle around G. The zero-radius case contains at most one distinct point. Five such sites contradict the hypothesis. This proves the bound.

There is additional structure at orders 20 and 21. A non-hull site cannot attain the diameter. Even after excluding the diameter, it must attain the second-largest distance, as the remaining six labels account for at most eighteen neighbors. Each farthest neighbor of such a site lies at a hull vertex, by the same strict convexity argument. All non-hull sites are consequently in strictly convex position themselves. To see this, take one non-hull site p and one of its farthest neighbors a with radius r equal to the second-largest distance. Every non-hull site lies in the closed disk of radius r about a. The tangent line to that disk at p exposes p uniquely among all non-hull sites. This works equally for points on a flat side of the outer hull that are not extreme points.

At order 21 every nondiameter site sees every lower length at least twice; exactly one of the seven has multiplicity two, the others have multiplicity three. Its centroid radius is determined by that unique deficient length, so no five such sites can have the same deficient label. At order 20 the deficit from three copies of each lower length is two.

For Erdős 132 the existing four-collinear and five-concyclic exclusions allow these geometric assumptions on a residual counterexample at order at least 17. The centered four-neighbor rank theorem further gives the local degree bound whenever the normalized board has transcendence degree at least two. Thus the high-transcendence, at-most-eight-distance residual case lies between 17 and 21 sites. This uses the published convex-polygon theorem as an ordinary mathematical input.
