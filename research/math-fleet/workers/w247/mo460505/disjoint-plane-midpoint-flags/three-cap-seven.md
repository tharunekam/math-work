# High Pasch degree forces multiple seven-direction overlaps

For a physical line e={a,b,c} write d for its Pasch count and M for the number of physical lines contained in one of its three [Pasch colors](three-cap-degree.md). The following bounds hold without any restriction on plane overlaps or the relative numbers of the two STS(13) types.

| d | Guaranteed distinct marked seven-direction overlaps |
|---:|---:|
| 36 | 2 |
| 37 | 12 |
| 38 | 24 |
| 39 | 39 |

A line L contained in T_c cannot share a plane with e, by the local STS(13) check. Its three points occur in different planes on e. The planes on a,L and b,L have at center c three fixed directions on L, the switched direction e and one additional switched direction for each of the three points of L. Different L give different pairs, since the two planes intersect exactly in L. This is the [skew-line construction](skew-line-six-planes.md).

## A direct estimate

For each of the 130 exterior planes through a, let x count neighbor directions of e, y count its T_a points, and m_z count lines of color z in the plane. Removing one point per monochromatic T_a line leaves a cap of size at most six, so y−6≤m_a. Removing one paired ray per monochromatic T_b or T_c line from the x neighbor rays leaves two opposite caps, so x−4≤m_b+m_c by the [opposite-cap parity argument](pasch-neighborhood-caps.md). Thus
$$
 -(4-x)(6-y)\le4m_a+6m_b+6m_c.
$$
For a positive left side use 4−x≤4 when y>6, and 6−y≤6 when x>4. By the [mixed moment](three-cap-product.md), summing the left side gives D=Σ k_i²−d²+120d−3120, with k_i the thirteen local Pasch counts on e. Each monochromatic line spans one plane with each center, so it is counted with total weight 4+6+6 across the three sums. Thus 3D≤16M. This gives 2,11,21,30 for the four successive degrees.

## The stronger integer certificates

At a center a record each non-e ray as AA, AV, VV, or BC, writing A=T_a, B=T_b, C=T_c and V for uncolored points. The five-ray groups from the planes on e have possible count vectors (0,0,5,0), (0,1,3,1), (0,2,1,2), (1,0,2,2), (1,1,0,3). In a two-Pasch plane the fourth type occurs at at most one of the three centers, checked in both actual models.

Write q for the four counts on an exterior rooted plane. Its vector v(q) has 15 coordinates: one, its four entries, then the ten unordered pair counts in lexicographic order (binomial coefficients on the diagonal). The total b=Σv(q) is exact. Each ray occurs twelve times. Each distinct ray pair from different groups occurs once, and each pair from the same group occurs zero times.

The [integer rows](three-cap-seven-certificates.json) give weights α,β, denominator K and coefficients h for every possible local degree profile at d≥36. The [verifier](three-cap-seven.cjs) checks h·v(q)≤K(αm_a+βm_b+βm_c) for every compatible exterior plane. It generates the six possible ordered pair colors per rooted ray on every root of both STS(13)s, with 1,213,056 colorings and 202 different tuples of counts. A count vector is tested whenever it can be drawn from six different groups. Its aggregate lower bound at that center is h·b/K. Summing across the three centers counts each monochromatic line with weight α+2β. The verifier takes the least sum allowed by the two-Pasch center rule and rounds up. The [receipt](three-cap-seven.json) records each rational minimum, including 56/5 for the first 37-Pasch profile, 261/11 for degree 38, and 39 for degree 39.

These multiplicities distinguish plane pairs for a fixed e. The same marked pair can receive a different switched direction when counting another e.
