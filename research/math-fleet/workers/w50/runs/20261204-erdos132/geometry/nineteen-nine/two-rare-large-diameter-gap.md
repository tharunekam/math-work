# Two rare distances at and above the √3 diameter gap

W50 had already proved the unrestricted ordinary result for D≥√3 in ../large-diameter-gap.md, and the stronger all-order range D≥√2 in ../diameter-gap-star/all-configurations-above-root-two.md together with its equality and square cases. This file supplies an alternative geometric proof, the explicit four-pair witness, and the source companion LargeDiameterGap.lean.

Let A be n≥5 distinct planar sites, with diameter D and second-largest distance L. **If D≥√3 L, at least two realized distances occur at most n times.** First suppose D>√3 L. The diameter is one by Hopf–Pannwitz. We exhibit a second at every cardinality. Rescale to L=1.

Since D>√3>φ, the [induced-path classification](golden-diameter-gap.md) gives a star or a triangle with all leaves at one triangle vertex o. In the latter case a site whose distances to all three triangle vertices are at most one is impossible: their squared sum is three times its squared distance to the circumcenter plus D², strictly larger than three. Thus all sites are o or at distance D from o. The unit pairs occur only on that circle. Each circle site has at most two neighbors at a fixed positive chord length, so the unit distance is rare.

Now let the diameter graph be a star with center o and leaf set B. Put E=B∪{o} and U=A minus E. All E-to-U distances are at most one. Every U-site belongs to the two unit disks about o and a chosen diameter leaf. Averaging its two squared disk bounds puts it in the disk of squared radius 1−D²/4 about their midpoint, whose diameter is strictly less than one. Hence U has no internal unit pair.

There is at most one unit pair in B. The leaves lie on the D-circle with mutual distances at most one. Their directions occupy an arc shorter than 60 degrees: relative to one direction every angle has absolute value below 60 degrees, and the separation of the two extremes is below 120 degrees, so it too is below 60 degrees. Chord length strictly increases with separation on this arc, so only its ends can give a unit pair.

If B has at least three leaves, each interior leaf has no unit neighbor in U. For z in U all its distances to B are at most one. With origin o this gives z·b>0 for every leaf b since D>1. On the arc between the two extreme leaves the scalar product with z is strictly concave, being a positive multiple of cosine in its positive half period. Thus |z−b|² at an interior leaf is strictly smaller than its maximum at the ends.

Between two disjoint color classes with all cross distances at most one, the number of unit pairs is at most the total number of active sites. Each maximum cross vector is an exposed vertex of the difference of the two convex hulls. Its supporting direction has a unique maximizing site from each class; a second site at the same projection would increase the squared distance. Rotating the supporting line of a planar Minkowski sum gives at most the sum of the two vertex counts; segments and singleton hulls obey the same inequality. This is the planar bichromatic diameter bound.

If B has no unit pair then all unit pairs cross from E to U, and L is rare. If B has a unit pair and at least three leaves, an interior leaf is inactive for cross pairs, leaving at most n−1 cross pairs. Adding the one internal pair still makes L rare.

It remains that B consists of two leaves a,b at distance one. Choose a=(−1/2,0), b=(1/2,0), o=(0,h), where h²=D²−1/4>11/4. Every z=(x,y) in U belongs to the three unit disks. Therefore y≥h−1>13/20, and (|x|+1/2)²+y²≤1 gives y≤√3/2<9/10 and |x|<3/10. The rectangle has width less than 3/5 and height less than 1/4 on this finite set, so its diagonal is less than 13/20. In contrast every U-to-E distance is at least D−1>7/10, by the triangle inequality using a diameter neighbor of the E-site. The internal E distances are one or D. Since |U|=n−3≥2, its positive diameter is realized below 13/20 only within U. It occurs at most |U| times by the planar diameter bound. This supplies the second rare distance when the penultimate one is frequent.

This proves the strict range.

## Equality at the threshold

Take D=√3 and L=1. In the triangle case a site outside the diameter endpoints must equal the circumcenter O, by the sum of three squared distances. Without O the previous circle argument applies. With O there is a pendant leaf x since n≥5. Put the attachment vertex o at zero and write b,c for the other two triangle vertices, so O=(b+c)/3. As |x|=|b|=|c|=D and |O|²=D²/3, expansion gives 3|x−O|²=|x−b|²+|x−c|²≤2. Thus d=|x−O| is positive and less than one. The number of d-pairs within the D-circle is at most its number of sites. At most two more pairs join O to that circle, by intersecting two distinct circles. All distances from o are one or D. The total is at most n.

For a star let oa be one diameter, putting o at zero. The midpoint disk enclosing U now has radius 1/2. If p,q in U are at unit distance, they are antipodal in that disk and p+q=a. Both have distance one to both o and a, by equality in the two-disk average. For another diameter leaf b, the inequalities |b−p|,|b−q|≤1 imply 2b·p,2b·q≥|b|². Adding gives b·a≥D², forcing |b−a|²≤0. Thus for two or more leaves, U contains no unit pair. The rest of the strict-case proof for multiple leaves applies, since h²≥11/4 still gives h>33/20.

Suppose oa is the unique diameter. If U has no unit pair, its absence gives the bichromatic bound as before. Otherwise the only possible unit pair in U consists of the two common unit neighbors p,q of o and a. Choose o=(0,0), a=(√3,0), p=(√3/2,1/2), q=(√3/2,−1/2). The old four sites give five unit edges. Each further site supplies at most one unit edge, to o or a. If any further site supplies none, there are at most n unit edges. We may therefore assume that all k=n−4≥1 further sites lie on the two open unit arcs joining p,q inside the lens.

## A coordinate proof of the four-pair count

Let C be the common midpoint of oa and pq. For each further site z let f(z) be its distance to the opposite anchor. The own-anchor distance is one and f(z)<1. The two antipodal squared-distance sums give

    f(z)² = 2|z−C|²+1/2 = |z−p|²+|z−q|².

Both distances from z to p,q are strictly smaller than f(z). Let R be the maximum squared distance from a further site to C. Then R<1/4, and the largest opposite-anchor distance F satisfies F²=2R+1/2. Two further sites have squared distance at most 4R<F². All old pairs have distances one or D. Thus F is the third-largest distance and occurs only on opposite-anchor spokes. With either anchor assignment its sites lie in the intersection of two distinct circles, so the two assignments supply at most four pairs.

LargeDiameterGap.lean gives the statement for the normalized lens in terms of the actual finite off-diagonal pair count divided by two. It also contains the golden path inequality, the common-midpoint condition, and the three-disk coordinate bounds used in the all-order proof. The ordinary proof received a separate geometric audit, including its equality case and the necessity of n≥5 there.
