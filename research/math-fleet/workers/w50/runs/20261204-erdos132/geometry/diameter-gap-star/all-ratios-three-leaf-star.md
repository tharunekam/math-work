# Every diameter star with three or more leaves has a rare second distance

Let A have n≥5 planar sites, let the largest and second-largest distances be D>1 and 1 after scaling, and suppose all diameter edges share a hub C. Let b be its number of diameter neighbors, and i=n−b−1 the number of other sites. If b≥3, the multiplicity of 1 is at most i+4≤n. This holds throughout D>1, with no lower bound on the ratio and no condition on the angular spread of the leaves. The diameter itself has b≤n edges. Thus this entire family satisfies the finite assertion of Erdős 132.

## Excluding unit edges on both rings

Place C at the origin and let B=A without C. Every pair of points of B has distance at most 1. For a circle of radius r≥1 centered at C, all its occupied sites in B lie on an arc shorter than π: their pairwise distances are at most 1, so all angular differences are ≤2 arcsin(1/(2r))≤π/3. Relative to any fixed occupied direction the other angles are in [−π/3,π/3], whose width is less than π. The two extremes then have angular separation at most π/3. A ring with zero, one or two sites needs no removal.

Fix any y∈B. For every occupied p on this ring,

    2y·p ≥ |y|²+r²−1 > 0.

The strict positivity uses y≠C and r≥1. The two extreme radial directions are in the open semicircle facing y. The unique short connecting arc lies entirely there. On this arc projection onto y is strictly concave as a function of angle: it is a positive constant times cosine. Thus for each strictly intermediate site p one has y·p>min(y·p₋,y·p₊). Subtracting twice this inequality in the squared distance formula gives

    |y−p| < max(|y−p₋|,|y−p₊|) ≤ 1.

Therefore only two sites of any such ring can participate in a unit edge of B. This conclusion concerns incidence with the diameter of B. It does not require an intermediate site to lie inside a triangle of A.

Apply this once to the r=D ring of b leaves and once to the r=1 ring of q unit neighbors of C. The rings are disjoint. For b≥3 the b−2 intermediate diameter leaves, and max(q−2,0) intermediate unit spokes, have no unit edge in B. Thus at most i+2−max(q−2,0) vertices participate in such edges. The planar diameter bound gives at most that many unit edges of B (or zero if none exist). Adding the q unit edges from C gives at most i+2+q−max(q−2,0)≤i+4. This proves the theorem.

## Consequences below the square-root-two ratio for one or two leaves

For b∈{1,2}, if the total multiplicity of 1 exceeds n, then q≥2 by deleting C and applying the diameter bound. The same incidence argument on the unit ring shows the q−2 intermediate spokes have no unit edges in B. After removing them the remaining core K has c=n−q+1 sites. The upper bound m₁≤q+c=n+1 is sharp, so actually m₁=n+1 and K has exactly c unit edges. Every site of K is an endpoint of a unit edge and is strictly extreme in its convex hull. Core saturation now holds for all D>1. In particular an intermediate C-unit neighbor has precisely one unit neighbor in the original configuration, namely C.

For a shorter radius r∈(0,1), all its C-spokes have endpoints in K. Fix one diameter leaf U. Every such spoke p satisfies U·p≥(D²+r²−1)/2>0; the possible angular directions are in an open semicircle. Suppose at least three such sites exist, ordered by angle, and let p be intermediate.

* If r²≤D²−1 then U·p'≥r² for every spoke p'. The projections of U on their unit radial directions are therefore at least r at both extreme directions and throughout the short arc between them. Every support normal of p over its two angular neighbors is inside that arc (subtract the two cosine inequalities). The leaf's projection in that normal is at least r, so p cannot be strictly separated from the other sites in B. In fact this excludes extremality in K itself, since U and the two extreme r-spokes are all in K. This contradicts saturation.
* If r²+(D−1)²≥1, take a unit mate y of p in K. One has |y|≥D−1 since |y−U|≤1. For every r-spoke p', 2y·p'≥|y|²+r²−1≥0. The two extreme directions cannot both be perpendicular to the nonzero vector y because they are distinct on a short arc of width less than π. On a nondegenerate subarc of the closed positive semicircle, cosine is strictly concave in its interior. Consequently y·p is strictly greater than the smaller of its two endpoint projections. This would give |y−p|<1, contradicting the unit mate.

These two intervals cover all radii whenever D²−1≥1−(D−1)², which is equivalent to D≥(1+√3)/2. At that lower ratio a saturated one- or two-leaf core has at most two hub spokes of every subunit length. Other steps in the previously archived third-distance proof require additional analysis below √2.

The more general support-normal calculation in star-leaf-support-below-root-two.md remains applicable to arbitrary spokes, but the direct equal-radius incidence estimate above settles the entire b≥3 case by itself.
