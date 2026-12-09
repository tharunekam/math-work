# Every three-dimensional section has weight at most 34

Scope: any regular elementary-abelian translation witness with (v,k,m)=(2187,3,27), with the short cap and vector hosts of CAP-SECTIONS.md. No assumption about nontranslation symmetries or a particular Bose root. This is a conditional necessary inequality, not the unrestricted existence theorem.

**Theorem.** If R is a three-dimensional vector subspace, then W(R)<=34. Consequently the fourth generalized Hamming weight of the rank-seven ternary code in WEIGHTED-CAP-SECTIONS.md is at least 74, improving 73. The bound 78 when the kernel is a host remains valid.

The previous proof HOST-SECTION-PACKING.md gives W(R)<=35 generally and <=30 for a host. SMALL-SECTION-FULL-PACKING.md excludes W(R)=35 when R contains exactly three shorts. At most two shorts gives weight <=24. Thus it remains to exclude a nonhost R with a short quadrangle and W(R)=35.

## Crossing-line count in R

Write b_R,c_R,d_R for the number of hosts intersecting R in dimensions 2,1,0. Incidence counting gives 3W(R)=4b_R+c_R-13 and b_R+c_R+d_R=109. At weight 35 this gives d_R=3b_R-9, hence b_R>=3. The b_R footprints inside PG(R) have at least two nonshort points each and are disjoint; there are only nine nonshorts, giving b_R<=4.

Every four-space U containing R has short count n(U)>=4; put e(U)=n(U)-4. There are forty such U and each outside projective direction occurs in exactly one. Hence
```
sum e(U)=108
sum W(U)=40*35+73=1473.
```
If U contains no host, its crossing-line packing contains all b_R lines of R, since each host intersecting R in dimension two still intersects U in dimension two; conversely each crossing line contained in R comes from such a host. A four-space containing a host has W(U)<=36 and cannot contribute to W>=37.

## Exact seven-short extension exclusion

For a seven-point cap in PG(U)=PG(3,3) with four shorts in R, normalize the quadrangle in R to the directions e1,e2,e3,e1+e2+e3, and one exterior short to e4. This is exhaustive by a linear change of coordinates preserving R. The other two short points must be outside R. Enumerate both among the remaining 26 exterior points, rejecting projective collinearity. There are 96 admissible normalized caps.

For each cap, and for q=3 or 4, enumerate all q-element collections of lines inside R whose nonshort footprints are disjoint. For each such selection try to add 14-q lines outside R, again with pairwise disjoint footprints and avoiding those already selected. The first program uses the full footprint branch on an uncovered point and the available two-footprint cardinality bound from SMALL-SECTION-FULL-PACKING.md. The independent program uses direct four-coordinate cap checks and enumerates the two-footprint matching subsets before considering size-three or size-four footprints. It does not use the available two-footprint union bound.

Both independently enumerate all 96 normalized caps, all 1920 disjoint inside triples and 384 disjoint inside quadruples. They find zero fourteen-line packings for either q. The first visits 505393 outside recursion nodes; the second tests 170424 eligible outside matching subsets for q=3 and 19920 for q=4.

Executed with g++ -std=c++20 -O3, both exit 0; exact source Git blob hashes verified by read-back:
* quadrangle-seven-full-packing.cpp: d8f4418f717de2b9776d0c9d9e900ebea88b308d, commit 7a374b11168cfe0f44620e97511acb40d586765c.
* quadrangle-seven-full-packing-independent.cpp: 7cb67d1b4e67ddc2d004bfdf38e758f2925e463d, commit 72ce75464c7dc7e83a4679e8483c9b06821f8ca8.

Thus any U of weight at least 37 has at least eight shorts, not merely seven: if it had seven, the no-host equation W=23+b-d/3 gives b>=14. Choose fourteen of the crossing lines retaining all b_R inside lines, contradicting the exhaustive packing result. Fewer than seven shorts are already excluded in SMALL-SECTION-FULL-PACKING.md.

## Eliminate b_R=4

No U can have weight 38. Such a four-space has ten shorts, fifteen crossing lines, and no contained host by the earlier exact extremal tuple and the new small-section bound. Its thirty nonshort points require all fifteen disjoint footprints to have size two. In particular all four inside lines would be secants of the quadrangle in R. Opposite secants meet at nonshort points, so at most three secants can be selected. Contradiction.

All U now have W<=37. The total 1473 requires at least 33 of them to have W=37, each with at least eight shorts and e(U)>=4. This requires at least 132 exterior shorts, exceeding 108.

## Eliminate b_R=3

If e(U)=0, then U cannot contain a host: any host has four shorts spanning its vector three-space, and the only four shorts would be the quadrangle in R, forcing that host to be R. So if W(U)=36 with e(U)=0, the no-host equation and small-section bound give b=13 and d=0.

The thirteen footprints on 36 nonshort points require at least three two-point footprints, and there can be at most three: all secants lie in R, and at most one of each opposite pair is permitted. Thus precisely three two-point footprints and ten three-point footprints partition the 36 nonshort points. All three secants are inside R, exhausting its three crossing lines; they cover only six of its nine nonshort points. Each remaining crossing line has one short point, necessarily in R, and since it lies outside R it meets R only at that short point. It cannot cover any of the remaining three nonshort points of R. Contradiction. Hence e(U)=0 implies W(U)<=35.

For all U we now have the inequality
```
2 e(U) >= 5 (W(U)-35)-3.
```
For W<=35 the right side is negative; for W=36 it is 2 and e>=1; for W=37 it is 7 and e>=4; for W=38 it is 12 and e=6, since such a section has exactly ten shorts. These are all possible integer weights by the prior W<=38 bound.

Summing gives 216 >= 5*(1473-40*35)-120 = 245, a contradiction. This eliminates b_R=3 and completes the proof.

No unrestricted existence claim, Lean kernel verdict, or upstream submission is asserted.
