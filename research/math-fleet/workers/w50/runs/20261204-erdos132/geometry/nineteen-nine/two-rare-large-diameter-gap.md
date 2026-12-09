# Two rare distances above the √3 diameter gap

Let A be n≥5 distinct planar sites, with diameter D and second-largest distance L. **If D>√3 L, at least two realized distances occur at most n times.** The diameter is one by Hopf–Pannwitz. We exhibit a second at every cardinality. Rescale to L=1.

Since D>√3>φ, the [induced-path classification](golden-diameter-gap.md) gives a star or a triangle with all leaves at one triangle vertex o. In the latter case a site whose distances to all three triangle vertices are at most one is impossible: their squared sum is three times its squared distance to the circumcenter plus D², strictly larger than three. Thus all sites are o or at distance D from o. The unit pairs occur only on that circle. Each circle site has at most two neighbors at a fixed positive chord length, so the unit distance is rare.

Now let the diameter graph be a star with center o and leaf set B. Put E=B∪{o} and U=A minus E. All E-to-U distances are at most one. Every U-site belongs to the two unit disks about o and a chosen diameter leaf. Averaging its two squared disk bounds puts it in the disk of squared radius 1−D²/4 about their midpoint, whose diameter is strictly less than one. Hence U has no internal unit pair.

There is at most one unit pair in B. The leaves lie on the D-circle with mutual distances at most one. Their directions occupy an arc shorter than 60 degrees: relative to one direction every angle has absolute value below 60 degrees, and the separation of the two extremes is below 120 degrees, so it too is below 60 degrees. Chord length strictly increases with separation on this arc, so only its ends can give a unit pair.

If B has at least three leaves, each interior leaf has no unit neighbor in U. For z in U all its distances to B are at most one. With origin o this gives z·b>0 for every leaf b since D>1. On the arc between the two extreme leaves the scalar product with z is strictly concave, being a positive multiple of cosine in its positive half period. Thus |z−b|² at an interior leaf is strictly smaller than its maximum at the ends.

Between two disjoint color classes with all cross distances at most one, the number of unit pairs is at most the total number of active sites. Each maximum cross vector is an exposed vertex of the difference of the two convex hulls. Its supporting direction has a unique maximizing site from each class; a second site at the same projection would increase the squared distance. Rotating the supporting line of a planar Minkowski sum gives at most the sum of the two vertex counts; segments and singleton hulls obey the same inequality. This is the planar bichromatic diameter bound.

If B has no unit pair then all unit pairs cross from E to U, and L is rare. If B has a unit pair and at least three leaves, an interior leaf is inactive for cross pairs, leaving at most n−1 cross pairs. Adding the one internal pair still makes L rare.

It remains that B consists of two leaves a,b at distance one. Choose a=(−1/2,0), b=(1/2,0), o=(0,h), where h²=D²−1/4>11/4. Every z=(x,y) in U belongs to the three unit disks. Therefore y≥h−1>13/20, and (|x|+1/2)²+y²≤1 gives y≤√3/2<9/10 and |x|<3/10. The rectangle has width less than 3/5 and height less than 1/4 on this finite set, so its diagonal is less than 13/20. In contrast every U-to-E distance is at least D−1>7/10, by the triangle inequality using a diameter neighbor of the E-site. The internal E distances are one or D. Since |U|=n−3≥2, its positive diameter is realized below 13/20 only within U. It occurs at most |U| times by the planar diameter bound. This supplies the second rare distance when the penultimate one is frequent.

The unrestricted finite conjecture still has an open obligation. This argument uses the strict gap.
