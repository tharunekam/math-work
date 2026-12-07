# Rare distances and the long distances seen from a diameter

Let A be a finite planar set of n ≥ 3 points. Write R for the number of realized distances with unordered multiplicity at most n. Fix any diameter endpoints a,b and let D=|a−b|. Write H for the number of distinct lengths strictly greater than D/2 which occur more than n times in A and occur on a spoke from a or b. Then

    n ≤ 5 + 8(R+H+1)(R+2)(4R+5).

In particular, if along a sequence of point sets the number of distinct distances is o(n), the number R tends to infinity. More explicitly, if s is the number of distinct distances and n≥5, then R ≥ sqrt((n−5)/(32(s+1)))−2. If R stays bounded, every diameter pair jointly sees a positive proportion of n distinct, globally frequent long lengths.

This is a mathematical consequence of the two-pencil geometry and the independently merged upper-rank multiplicity bound. It is a research corollary, beyond the exact H3 submission. Its separate complete Lean verification is pending.

## Endpoint restriction

Put K=R+2. Let T contain D/2 and the realized lengths greater than D/2 on spokes from a or b, and put t=|T|. Then t≤R+H+1. By the triangle inequality, each point is on a circle of radius in T about at least one of a,b.

At a, let the positive horizontal direction be ab. If u≠a lies in A, its horizontal coordinate is positive, since 2(b−a)·(u−a)=D²+|a−u|²−|b−u|²≥|a−u|². Thus all such points have angles in an open semicircle. From v≠a, distances along an a-centered circle increase strictly when the angular position of u moves farther to either side of the angular position of v. Consequently, if uv has one of the K largest lengths in A, and neither endpoint equals a or b, u belongs to the first or last K positions on its chosen circle. Otherwise K distinct larger distances would be realized from v. The same argument applies at b and to v.

All edges of the K largest lengths disjoint from {a,b} therefore lie in a common set B⊆A of at most 4tK sites. No exclusion of lengths in T is required for such edges. The two-pencil candidate uses the easier exclusion of T to handle every edge of each selected length at once.

## Counting the two frequent lengths

Assume A has at least K distinct lengths. At most R of its top K are rare, so there exist two distinct frequent lengths e,f among them. Together their edge sets have at least 2n+2 unordered edges.

At most n+7 of those edges meet a or b. Indeed, there are n−2 other sites. Each contributes at most one such edge, except for those sites whose distances to both a and b belong to {e,f}. There are at most eight exceptions: the four pairs of radii determine at most two common points each since a≠b. Add at most one edge ab.

There remain at least n−5 edges of lengths e,f entirely inside B. Each of e,f has at most K−1 larger lengths on B since B⊆A. By the merged upper-rank bound, its unordered multiplicity on B is at most (4K−3)|B|. Thus n−5 ≤ 2(4K−3)|B| ≤ 8tK(4K−3). This yields the displayed inequality.

If A has fewer than K lengths, n−2 ≤ 2(K−1)² by the usual two-center distance count: after removing two pins, the ordered pair of distances to the pins has fibers of size at most two. This also implies the displayed bound, since t≥1 and K≥2.

Finally, t≤s+1, so n−5 ≤32(s+1)(R+2)² in both cases. The proof applies to any chosen diameter pair. It leaves open the unrestricted case where linearly many distinct frequent long lengths occur.

## Existing formal input

The upstream declaration is OMA.R_erdos_132_R2.pairMultiplicity_le_of_upper_rank, in reductions/erdos-132.R2.lean at eaa7d9e2bb27066f8f2a5a5493a2b67039912812. It gives (4m+1)|B| for a positive distance with at most m distinct larger lengths. The exact canonical two-pencil candidate and its checker are recorded in the W50 worker state.
