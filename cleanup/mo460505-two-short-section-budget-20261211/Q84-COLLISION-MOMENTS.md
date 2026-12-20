# q=84 all-triple endpoint: quadratic moments with dual line collisions

Scope: conditional support for W102's regular ternary elementary-abelian translation model, common-host weight-21 reduction. Original model and constructive ownership remain with W102 and earlier contributors. Extends Q84-ALL-TRIPLE-PARITY.md at fbdfee4e4a2235ed967a59c6fe44f832e4cb2944. This is not a root proof or a new submission.

**Theorem (finite computational obstruction).** Let fifteen distinct planes of PG(4,3) have ell unordered pairs meeting in a projective line, with ell<=5. Let O be their odd-incidence point set. The combinations (ell,|O|)=(1,7),(2,5),(2,9),(3,7),(4,9),(5,7) are impossible. Consequently the earlier q=84,D=45 necessary relaxation has only 21 remaining arithmetic rows, down from 43 (and from the original 164). This does not exclude the entire equality case.

## Quadratic moment condition

Take the dual annihilator lines. Write k(y) for their incidence multiplicity, S for its odd support, and C for the points with k(y)>=2. As in the preceding note, S equals the symmetric difference of the hyperplanes orthogonal to O, and sum k=60, sum binom(k,2)=ell. Since ell<=5, k<=3. If a points have k=2 and b points have k=3, then ell=a+3b, |C|=a+b, |S|=60-2(a+b), with exactly b points of C in S.

For a point y use any nonzero vector representative and set A(y)=yy^T over F_3; changing representative multiplies the vector by -1, leaving A unchanged. For a projective line with independent representatives u,v its four points have representatives u,v,u+v,u-v. Their matrix sum is 3(uu^T+vv^T)=0. Summing over fifteen lines, and using k=1_S+2*1_C, gives

    Q(S) := sum_{y in S} A(y) = sum_{y in C} A(y)    in F_3.

This condition includes all coordinate hyperplane quadratic moments; it holds even for intersecting dual lines. It is necessary, not sufficient for actual lines.

## Normalization and finite enumeration

Since |O| is odd, the inverse image of the odd-zero evaluation words among all 243 linear functionals has size 2|S|+1. If representative columns of O have rank r, this number is divisible by 3^(5-r). Choose a basis of r points of O and move it by GL(5,3) to the first r coordinate points; the other |O|-r points must be in PG(r-1,3) and distinct from the axes. Dual transformation is contragredient, preserving all conditions. Rank <=2 cannot contain five or more distinct points.

The possible collision patterns (a,b) for ell=1,2,3,4,5 are respectively (1,0),(2,0),{(3,0),(0,1)},{(4,0),(1,1)},{(5,0),(2,1)}. For |O|=5, ell=2 requires |S|=56; 113 is not divisible by three, so rank five and O is exactly a basis. Its symmetric difference has size 60, not 56, by the elementary even-Hamming-weight word count.

The first C++ implementation constructs all normalized supports for |O|=5,7,9 at ranks 3,4,5. It computes Q(S) using coordinate and pair-sum hyperplane populations, and exhaustively indexes all distinct one-, two- and three-point sums of A(y). It finds the following cardinality candidates and zero qualifying sums (for c=1 allow either parity, c=2 allow zero or one inside S, c=3 allow zero or one inside S):

| O | rank | S | cardinality candidates | qualifying correction sums |
|---|---:|---:|---:|---:|
|7|3|58|172|0|
|7|4|58|3136|0|
|7|5|58|1060|0|
|7|5|54|1660|0|
|9|5|56|1584690|0|

A separately executed JavaScript direct outer-product enumeration agreed on all |O|=7 counts for sizes 58 and 54. The second C++ implementation constructs projective vectors in lexicographic order, computes Q(S) directly by summing the outer products, uses base-three matrix keys and independently confirms zero two-point sums among all 1,584,690 normalized nine-point size-56 supports. For the |O|=7,ell=5 remaining pattern a=5,b=0,S=50, rank five is forced by 101 mod 3. There are 200 cardinality candidates among 6670 normalized supports. The second implementation indexes every unordered pair and searches every triple of distinct points outside S, requiring the complementary pair to be outside S and disjoint. It finds zero five-point sums. Thus all |O|=7 cases here are excluded.

## Four double points: exact line-cover search

For |O|=9,ell=4 the pattern (a,b)=(1,1) is already excluded by the size-56 two-point test. The other pattern (4,0) requires |S|=52, rank >=4 since 105 is divisible by 3 but not 9. The third C++ implementation enumerates every normalized support of ranks four and five and all C(121,4)=8,495,410 distinct four-point moment sums. It retains all four-point sets C disjoint from S with Q(C)=Q(S).

| rank | normalized supports | size 52 | any matching matrix | disjoint correction tuples |
|---|---:|---:|---:|---:|
|4|376992|122220|0|0|
|5|7160245|674200|205200|20480|

For every retained tuple the line multiset must cover each point of S once and each point of C twice, and no other point. The verifier generates all 1210 projective lines as the spans of unordered pairs of distinct points and deduplicates their four-point masks. It maintains a mask R of points requiring at least one further incidence and a mask T of points requiring two. Choosing an unused line L subset R updates R to (R minus L) union (T intersect L), and T to T minus L. A point in R with no eligible unused line is impossible. Otherwise branching over every eligible line through a chosen point is exhaustive; one must occur in any completion. Since 52+2*4=60, an empty remaining mask would require exactly 15 distinct lines. The implementation returns zero full covers among all 20,480 tuples, visiting 82,832 recursive nodes. This excludes (4,9). This full-cover search has not received an independent second implementation; its mathematical reduction and code are available for owner review.

## Exact committed and locally executed sources

All three compiled with g++ -O3 -mpopcnt and ran to exit zero. Git blob IDs of the files executed locally match the immutable remote readbacks.

- q84-correction.cpp: commit 071b6577f0f6073ae388d81406d297f6772f79e1, blob b8dbeaa539aa80fc23eb88e77a1e58701798269f, SHA-256 8f518da92967c5ad9bd20de2fc05a0b7bb3a6d8baeec3b37feb2f53d407f48a4.
- q84-correction-independent.cpp: commit 331f7e4117f0fdb38e85d9fb256f369fa4ea0fec, blob 955e116ded589a9a25792dfa7d008304a1f74f1a, SHA-256 6cd96567cf05d911b8428462a0be3282abe668d24831dc99e7eb2764255fa0ee.
- q84-correction-cover.cpp: commit 6354b28f3659948bed1168ac822d00e31142da94, blob 73878132da67346f63f99daed0fbed2c0408833f, SHA-256 1ea2181a70a4bdcda9c3c1b3973aaf0fd1eca76d8c0f866460a74985cf4434ad.

The previous 43 surviving rows lose 12+3+4+1+1+1=22. Remaining (ell,|O|): (0,13):13; (0,17):2; (1,11):3; (1,15):2; (2,13):1. These are necessary arithmetic profiles, not realized geometric configurations.

## Lean support

Q84CollisionMoments.lean at 88904da063f56e9b79d10c1f83352b1d99652e2c, blob dfaab9ddb8fb50cfa536daaf3a3a36fa534e88c7, contains four supporting scalar identities and bounded arithmetic declarations. Pinned native workflow at 5f4179eb84892b759fc6fdc7bb76ef350e304853, run 49023917961, in progress when checked. No kernel acceptance or axioms are claimed yet. The finite cover census and geometry are not formalized by these auxiliary identities. Independent owner review is required before integration.
