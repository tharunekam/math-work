# Row-specific two-link pools and exact overlap moments

Generation 7, W67 independent lower-construction strand. Extends e7c0346100368afc55ff57dfd0171a8db0756db8; no finite marked constraints or upper-bound claims. This is a mathematical lower bound, not an exact density or an official Lean verdict.

## Two-repeat overlap identities

Use three group colours, N outside colours, and a common uniform label coordinate of length L on each physical fibre, with L>=a>=2 and t divisible by L. In each a-link row give the two other group colours disjoint L-type pools. Assume the outside colour map is injective in each row, with one outside colour per type (in particular q=N, n-1=q+2, N>=2L, where q=k-a-1 and n=N+3). Write P,Q for the two reciprocal pools as subsets of outside colours; put O=|P intersect Q|. Two repeated fibres of size a select a distinct labels each, giving X subset P and Y subset Q of size a. An outside singleton is allowed exactly when its colour lies outside X union Y. All singleton colours must be distinct. For b outside singletons, rank r=2a+b, their count is C(N-2a+|X intersect Y|,b). Count pairs containing a marked j-subset of the intersection to obtain

    sum_{X,Y} C(|X intersect Y|,j) = C(O,j) C(L-j,a-j)^2.

Vandermonde therefore gives the exact coefficient of t^r:

    L^(-2a) sum_{j=0}^a C(N-2a,b-j) C(O,j) C(L-j,a-j)^2.

Use zero for binomial coefficients outside their valid range. This counts actual choices for every permissible rank, not merely the first moment. It is restricted to injective outside maps; noninjective maps still require the weighted matching approach in unequal-multiplicity-matching.md.

For one group singleton and one outside singleton, r=2a+2, let C,D be the remaining group colour's pools in the two rows, with common uniform label z. Let m count labels z for which the two maps give the same outside colour. The two forbidden sets have size a+1 each, since the pools are disjoint within each row. Their expected intersection size is

    (a/L)^2 O + (a/L^2)(|P intersect D|+|C intersect Q|) + m/L.

The four cross-row intersections are disjoint as sets of colours because within each row the two pools are disjoint. Thus the coefficient of t^r is C(L,a)^2/L^(2a) times

    N-2a-2 + (a/L)^2 O + (a/L^2)(|P intersect D|+|C intersect Q|) + m/L.

Common colours of C,D can always occupy identical label positions so m=|C intersect D|. In the three-colour group each pool participates in only one such same-target comparison, hence these alignments can be chosen simultaneously. No independence of two labels on the same physical vertex is assumed.

## Rank six: optimizing the two-link rows

Take n=k=10, r=6, three disjoint three-colour groups and one residual colour. Keep the base, single-repeat, internal and designated multiplicity classes of heterogeneous-row-pools.md. For s=2 there are seven types and seven outside colours. At each root choose two disjoint ordered three-element pools of outside colours and one unused outside colour. Each complete choice of one representative per partner raises two distinct type sizes from one to two. Consequently the balanced B2=85 is unchanged. For s=3 use the previous heterogeneous 3+2 pool arrangement with the other two outside colours sharing one type, giving B3=63; B4=32 unchanged. All maps act on common physical fibres of size t divisible by 6, using uniform labels mod 3 or mod 2 as appropriate.

For each pair of repeated colours, with a=2,L=3,N=7, write cross=|P intersect D|+|C intersect Q|. The two-outside-singleton coefficient is (27+12O+C(O,2))/81. The one-group-one-outside-singleton coefficient is (9+4O+2 cross+3m)/81. Three repeated fibres of size two are compatible exactly when their two labels are distinct in each fibre, giving 1/27.

For the (2,3,1) class at a 3-link root j, the two incoming 2-link pools each have size three. Denote their overlap by o'. Choose the disjoint 3- and 2-element 3-link pools to maximize 63+8x+9y in units 1/972, with x,y the corresponding overlaps. Since x<=3,y<=2,x+y<=6-o', the maximum is 105-8 max(0,o'-1). It is attainable by first selecting two elements of the second incoming pool, preferring those outside the first, then filling the first pool to maximize its intersection. Fill any spare slots with unused outside colours. This works for either choice of the 3-pool partner. For the (3,3) class there can be at most one reciprocal choice of 3-pool partners per group, attainable independently of the row scores, giving 1/729.

The exact group objective in units 1/2916 is therefore the sum of 36 times both pair numerators over all three pairs, plus 108, plus three times the three mixed scores, plus 4. Fix the first row by a permutation of the seven outside colours. Each remaining row has 35*4=140 choices. Exhaustively evaluating 19,600 pairs of rows gives optimum 9865 (27 maximizers), compared with the previous 9601. The following explicit ordered pools give it, with local group colours 0,1,2 and outside colours 0,...,6:

    P01=(0,1,2), P02=(3,4,5)
    P10=(0,1,2), P12=(3,4,6)
    P20=(0,1,5), P21=(3,4,6)

Common-label positions agree for all shared colours in the same-target comparisons. The pair numerators in units 1/81 are (66,27), (39,21), (66,27) respectively. For the mixed classes use 3-link pools:

    j=0: 3-pool partner 1, P=(0,2,3), Q=(1,5)
    j=1: 3-pool partner 0, P=(0,1,2), Q=(3,4)
    j=2: 3-pool partner 0, P=(0,3,5), Q=(4,6)

Their scores are 97,105,97. The reciprocal pair is {0,1}. Total 8856+108+897+4=9865.

For clarity, the clique obstruction is the full-fibre type criterion: a mixed k-clique with s repeated vertices in a fibre, 2<=s<=r-2, would force every (r-s)-subset of its k-s remaining vertices to have distinct types in only k-s-1 types, impossible by pigeonhole since r-s>=2. With s>=r-1 a mixed clique contains a forbidden (r-1,1) edge. A clique with no repetitions projects to the base; a monochromatic clique is excluded internally. This is the same physical criterion as PhysicalMultiplicityLink, not a new upper-bound argument. Each counted class is disjoint by its multiplicities and repeated roots. The displayed row maps satisfy all criteria simultaneously.

Use the base of 209 six-sets on ten colours (one omitted), the single-repeat contributions, and ten internal extremal copies. The unchanged base and single-repeat numerator after multiplication by 6! is 541680 = 720*209+10*(360*85+120*63+30*32). The three groups each contribute (9865/2916)t^6. Taking t through multiples of 6 and using existence of the limiting density gives

    (10^6-10)d(10,6) >= 541680+2160*(9865/2916) = 14822660/27.
    d(10,6) >= 1482266/2699973.

The improvement over e7c03461 is 176/899991. The optimization concerns only this restricted pool model; no global optimality is claimed.

## Executed checks

row-specific-two-pools-replay.js and row-specific-two-pools-receipt.json contain the actual exact arithmetic replay: 19,600 partition cases, 630 three-link pool checks, 365 general overlap formula cases with 14,920 label-pair checks, and 464,223 physical candidate checks at t=6 (157,840 accepted designated extra edges per group). The arithmetic enumeration is not a Lean kernel certificate. The root remains IN_PROGRESS; the official physical and counting bridges still require verification.
