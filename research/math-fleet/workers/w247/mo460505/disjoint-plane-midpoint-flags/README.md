# Reflected triangles between disjoint planes

Across all mixtures of the two local plane types, [reciprocity between the physical line pencils](mutual-line-pencils.md) forces **3,184,790 ordered reflected triangles** on at least **22,042 unordered disjoint plane pairs**. A [four-plane calculation on noncoplanar corners](tetrahedron-first-hulls.md) classifies all 8.1 billion marked face choices for the known-products closure test. The [canonical halves of the local lines](grid-complement-halves.md) give an unrestricted line-disagreement bound and a second block design in the all-cyclic case. The [signed cross-center moment test](cross-center-flag-moments.md), [maximal-arc completion](cyclic-arc-completion.md), [four concurrent plane endpoints](quadrangle-signings.md) and [three-pencil construction](triangle-side-pencils.md) give further independent restrictions.

In a 133-point Steiner triple system in which every noncollinear triple generates a 13-point plane, let $n$ count its noncyclic planes. Then there are at least $2{,}879{,}184+960n$ ordered flags $(P,R,z,S)$ of the following kind. The planes $P,R$ are disjoint, the center $z$ is outside both, $S$ is an unordered noncollinear triple in $P$, and all three points of its image under the Steiner involution $t_z(x)=zx$ belong to $R$. Their images are also noncollinear. Otherwise their line and $z$ generate a plane containing $S$ and $z$, contradicting $z\notin P$.

This accounts for at least 6.30% of the 45,645,600 choices of $P,z,S$ before requiring the image plane to be disjoint from $P$. At least **20,245 distinct unordered disjoint plane pairs** support these flags, and at least 660 of the 1,463 physical planes occur in them. Each fixed ordered pair supports at most 352, and some center admits at least 21,648. The calculation below supplies the initial 2,629,500 bound. The [joint profile count](joint-profiles.md) proves the stronger figures by weighting the local line profiles and the numbers of disjoint extensions together. [Center and line-packing bounds](several-centers.md) · [Nine-match equality obstruction](saturated-centers.md) · [Physical point-pencil bound](physical-pencils.md) · [Nine-direction intersection gap and triangle-free overlaps](nine-directions.md) · [Degree and Johnson moment bounds](nine-direction-graph.md) · [Exterior secant counts and the fourteen-hole equality case](exterior-secants.md). Existence of the full system remains open.

## The nine products of two disjoint coplanar lines

Take disjoint lines $L,M$ in one STS(13). The nine products $ab$, for $a\in L,b\in M$, lie on the other seven points. Products in a common row or column are distinct. The sorted seven multiplicities have the following complete census over the 130 unordered disjoint line pairs.

| Profile | Multiplicities | Cyclic model | Noncyclic model | Pairs of equal entries | Collinear triples of equal entries |
| --- | --- | ---: | ---: | ---: | ---: |
| A | 1,1,1,1,1,2,2 | 78 | 48 | 2 | 0 |
| B | 0,1,1,1,2,2,2 | 52 | 72 | 3 | 0 |
| C | 1,1,1,1,1,1,3 | 0 | 10 | 3 | 1 |

The verifier constructs the cyclic system from the translates of 014 and 027, performs an explicit four-block Pasch trade for the other model, checks all 78 pairs in each system and enumerates the 130 disjoint line pairs. Their different C counts distinguish the models. The classification into exactly two STS(13) is standard, and the earlier W247 enumeration checks all 115,200 completions with one labeled point pencil normalized. [Classification source](https://doi.org/10.1002/jcd.21906) · [W247 normalized enumeration](https://github.com/tharunekam/math-work/tree/dae2fcede812351e28fd993787d6ca4bb24f07aa/research/math-fleet/workers/w247/mo460505/eight-lifts-on-four-directions/physical-line-parity).

## Counting coplanar pairs across two disjoint planes

Write $E(P,R)$ for the number of pairs $L\subset P,M\subset R$ lying in a common plane. That plane is unique. There are 2,926 physical lines, 1,463 planes, 66 lines and 143 planes through a point, and 13 planes through a line. These follow by counting pairs or noncollinear triples in the ambient space and its planes. A fixed plane $P$ has 312 other planes sharing a line and 910 sharing a single point, leaving 240 disjoint planes. The two intersection counts are $26\cdot12$ and $13\cdot142-3\cdot312$.

There are 2,120 lines $M$ disjoint from $P$, after excluding 26 contained lines and $13(66-6)$ tangents. Let $m(M)$ count lines of $P$ coplanar with $M$. There are $26\cdot12\cdot10=3,120$ incidences counted by Σm, since a fixed line in an STS(13) is disjoint from ten lines. The 13 planes on $M$ partition $P$ by their nonempty intersections. Exactly $m$ intersections are triples and $13-3m$ are singletons. Consequently exactly $2m$ planes through $M$ are disjoint from $P$. Thus, summing over ordered choices on the second side,

`sum over R disjoint from P of E(P,R) = 2 sum over M of m(M)^2 >= 10,240.`

For 2,120 nonnegative integers summing to 3,120, smoothing any difference of at least two minimizes their squared sum at 1,120 ones and 1,000 twos. This gives 5,120 before doubling.

## Weight of a local profile

Fix two disjoint lines $L,M$ in one plane $Q$ and specify which line belongs on which external side. Each line has 12 other incident planes. Intersect the exterior ten-point parts of these two pencils to obtain a 12-by-12 grid. The 120 exterior points of $Q$ are partitioned among its cells. Distinct planes intersect in zero, one or three points, and the chosen lines share no points in $Q$. If $u$ cells have size three, then $120-3u$ have size one and $24+2u$ are empty. No row has more than three triple cells, because its row sum is ten. Therefore the local profile extends to between 24 and 96 ordered choices of *disjoint* external planes with these specified sides.

Let $A,B,C$ be the three profile counts for $P,R$. Then $E=A+B+C$. Over all ordered disjoint $P,R$, the contribution to the sum of $2B-C$ per local plane $Q$ is at least 4,992 in both types. For cyclic $Q$ the bound is $4\cdot24\cdot52$. For noncyclic $Q$ it is $4\cdot24\cdot72-2\cdot96\cdot10$. Both coefficients incorporate the two orders of the local lines.

## Passing from pairs to noncollinear triples

For fixed disjoint $P,R$, let $S_z=\{a\in P:t_z(a)\in R\}$ with size $s_z$. Summing over the 107 exterior centers gives Σs = 169, one for each pair in $P\times R$. Two distinct members of $S_z$ and their images belong to the plane generated by $z$ and the two members. Its intersections with $P,R$ are the respective disjoint lines. This assigns every pair collision to one local profile and reverses uniquely. A collinear triple in $S_z$ gives a single C incidence by the same argument, and every C incidence gives one such triple. In particular

`J = sum_z binom(s_z,2) = 2A + 3B + 3C,     sum_z #{lines contained in S_z} = C.`

The integer inequality $3\binom{s}{3}-2\binom{s}{2}+s=s(s-2)(s-3)/2\ge0$ holds for all $s\ge0$. Subtracting three times the number of matched collinear triples gives at least $2J-169-3C=4E+2B-C-169$ as a lower bound for three times the noncollinear flag count for this pair. The total ordered count $N$ therefore satisfies

`3N >= 1,463 (4 × 10,240 + 4,992 - 169 × 240) = 7,888,496.`

Reversing the ordered planes and replacing $S$ by $t_z(S)$ is a fixed-point-free involution. Thus $N$ is even, giving the stated 2,629,500 bound.

## Relation to the earlier W102 calculations

W102 obtained the local mitre counts (zero and ten in these models) and used them to bound the number of coincident full 13-direction projections at a fixed center. They are precisely the C entries in this table. Its third-order direction census counts support triples with multiplicity. The present double count concerns separate planes that are physically disjoint and share three reflected endpoints. Their *full* projected supports can be different. The input reused from W102 is the mitre interpretation and the local classification. [Mitres](https://github.com/tharunekam/math-work/blob/d902b42dd18a2fd493498891af6423b884126a7e/research/lefttosolve/mo-460505/MITRES.md) · [Construction criterion](https://github.com/tharunekam/math-work/blob/d902b42dd18a2fd493498891af6423b884126a7e/research/lefttosolve/mo-460505/CONSTRUCTION.md) · [Third-order direction census](https://github.com/tharunekam/math-work/blob/d902b42dd18a2fd493498891af6423b884126a7e/research/lefttosolve/mo-460505/w102/TRIPLE-PROFILE.md).

Run `node verify.cjs` and compare the JSON output with `receipt.json`. Run `node joint-profiles.cjs` for the strengthened totals.
