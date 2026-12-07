# Upper-ranked distances incident to arbitrary specified centres

Let A be a finite set of distinct Euclidean plane points, W a subset of A, and P a set of q distances among the K largest distinct positive distances of A. Define d(y) as the number of w in W with |y-w| in P. For K≥1 the following estimate holds for every W:

    Σ_{y∈A} max(d(y)−1,0) ≤ q(4K−2)|W|.

The stock Lean sources, pending the directly logged checker result, use the algebraic line sweep below and target q(4K−2). The separate CyclicGapBlocks and CyclicArcRanks files formalize the discrete and sorted-lift parts of an alternative cyclic-interval proof.

## A circle with point-dependent half-planes

Let X be a set of m points on one circle. Call a point y eligible if a closed half-plane cuts out an arc of angular length strictly less than π whose endpoint is y and whose complement contains at most t points of X (equivalently the arc contains at least m−t points). The tangent case is allowed. Then at most 2(t+1) points are eligible.

For the elementary 3t+2 bound, fix one witness arc and sort the points of X inside it. Any witness half-plane at an eligible y cannot contain two points lying on opposite sides of y in this order: the short subarc between such two points lies strictly inside the second plane at y. Hence all points on one side of y are among the t exceptions to its own arc, even though each y may choose a different arc. The fixed witness omits at most t points. Its first t+1 sites, its last t+1 sites and the omitted sites cover all eligible points.

For the sharper bound write k=t+1. If m≤2k the assertion is immediate. Otherwise order all sites cyclically and label the m positive angular gaps between consecutive sites. An eligible y has a direction from y toward the interior of its witnessing arc. The (m−t) sites beginning at y in this direction occupy total angular span less than π: they all lie in the witnessing arc. The complement of this consecutive list of m−t−1 gaps is a consecutive block of k gaps, contains more than π angle, and has y as one endpoint. The same reasoning applies when y is the last rather than first site in the chosen counterclockwise order.

Any two blocks containing more than half the total angular mass intersect in at least one gap. A pairwise intersecting family of k-gap cyclic blocks in a fixed cyclic order on m≥2k gaps contains at most k blocks. Normalize the initial index of one block to zero. Every other start meeting that block has unique offset in {−k+1,…,k−1}. Two offsets j and j−k cannot both be present, since the corresponding k-blocks are disjoint even modulo m. The k possible residues mod k then give the claimed cap. There are at most two eligible point endpoints per heavy block. For t=0, an equilateral triple shows that a particular three-point circle can have fewer than two eligible sites; two sufficiently close sites realize equality.

## Sharp bound by an algebraic line sweep

A tight positive cap at y contains m−t points. All its contained points other than y lie on a single strictly open side of the diameter through y: equal squared radii and z≠y imply y·z<|y|², while the cap inequality q·z≥q·y>0 gives det(y,q)det(y,z)=|y|²(q·z)−(q·y)(y·z)>0. The antipode of y cannot be among them.

Start from one witnessing normal and perturb it to a direction g nonorthogonal to every shell point, retaining all the strict positive signs. This leaves at most t sites on its negative side. Set h to the quarter-turn of g. The pencil h−s g crosses each site x at its unique scalar s_x=(h·x)/(g·x). Sweep in increasing order, breaking equal-slope ties arbitrarily. The negative-side population starts at at most t, ends at at least m−t, and changes by exactly one per site. When y is eligible, at least m−t−1 other sites are strictly on one side of the line at s_y. Those sites have no ties with y and keep that same side before and after the single event. Thus this individual flip lies entirely among the bottom k=t+1 counts or entirely among the top k counts, even if the sweep simultaneously crosses an antipodal pair.

Clip the population (after subtracting k) to the interval [0,m−2k], with the elementary bound m≤2k handled separately. The clipped potential rises in total by m−2k, gains at most one per event, and gains zero at every eligible event. There must be at least m−2k other events among the m flips. This establishes the bound 2k. The proof works on ℝ-coordinate dot products and finite orderings and does not use a trigonometric identification of angles.

## Charging cross-incidences

For each site y with any hit, select a closest marked centre v in W, resolving ties arbitrarily. Charge all other hits at w to the ordered data (w,r=|y−w|). Write s=|y−v|≤r and D=|v−w|>0. For fixed w,r consider the sites X on that circle. Each global length greater than s can be attained at no more than two points of X as a distance to v: two circles with different centres intersect at no more than two points. There are at most K−1 such lengths. The disk of centre v and radius s thus misses at most t=2(K−1) sites of X.

In coordinates centred at w, that disk is the half-plane 2(v−w)·(x−w)≥r²+D²−s² on X. Its positive threshold gives a short arc, and y attains equality. The upper bound on eligible y in this shell is consequently 2(t+1)=4K−2; the non-cyclic version gives 6K−4. Summing over centres and selected radii pays every unit of Σ(d(y)−1)₊. Identical choices of v and equally distant hits obey the same argument. Empty sets and empty palettes have zero excess.

## A consequence for every shallow exposed site

Write n=|A|, R for the number of its globally rare positive lengths (unordered multiplicity ≤n), and H(o) for its number of globally frequent positive lengths attained from a site o. Suppose deleting t other sites makes o a vertex of the convex hull of the retained set. The common support lemma selects two frequent top-K lengths, K=R+2, and a set B of size at most 2K(R+H(o)+1). All edges of these two lengths avoiding the deleted sites and o have both endpoints in B. This applies once the spectrum has at least K values and at least three sites are retained; if not, use the elementary two-pin bound or t≥n−2.

For these two lengths let C=8K−4. With W the deleted sites plus o, the number of oriented edges lost is at most twice n+C(t+1). The total number of oriented edges of both lengths is at least 4(n+1). On B each of the two joined contributions is counted directly by rows: applying the localized incidence estimate with both site and centre set B gives at most (C+1)|B| oriented edges. It follows that

    n≤2+2(R+1)²  or
    n+2≤(8R+12)(t+1)+(8R+13)(R+2)(R+H(o)+1).

The coarse ordered-arc argument instead has coefficients 12R+16 and 12R+17. These estimates apply separately to every site satisfying the exposure condition. In particular, for fixed R and t≤ε_R n with ε_R<1/(8R+12), every such site pins a number of globally frequent lengths growing linearly with n. The separate aggregate conclusion that many sites pin linearly many lengths also follows by iterating Moser's convex-polygon pinned-distance result on a large convex layer. Its quantifiers differ.

## Reproducible finite check and proof status

The standalone JavaScript regression enumerates all 4,095 nonempty subsets of the 12 integer points of x²+y²=25, all budgets t up to the subset size and all possible changes of normal ordering, including the exact critical directions. The 28,671 subset-budget cases all obey both constants and 792 nontrivial cases attain 2(t+1). A second exact regression checks both tie orders on each permitted line sweep. In 42,742 sweeps (36,198 containing ties) it checked all 268,752 individual flips, including 251,424 eligible flips; no eligible site changed the middle potential. These regressions check finite geometry only. Exact kernel grades, when available, are recorded separately by immutable source revision, toolchain and job log.
