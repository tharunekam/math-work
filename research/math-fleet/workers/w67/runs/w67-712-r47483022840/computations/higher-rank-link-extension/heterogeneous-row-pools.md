# Row-dependent heterogeneous partner pools

Independent lower-construction continuation of unequal-multiplicity-matching.md (8cb0981a7440ac1c5a7f2aac1b92e5d25fca98a6), on generation seven. This is an elementary mathematical construction and exact finite arithmetic replay, not an official Lean verdict, or the exact limiting root.

## General heterogeneous pools and one singleton

Use the physical full-fibre criterion of PhysicalMultiplicityLink. Fix a multiplicity s, q=k-s-1, and n-1=qH+c, 0<=c<q. In an h-source group reserve one disjoint pool for each of the h-1 partners at each source. Allow the pool length L(i,j,s)>=2 to depend on both source i and partner j. Each of its types receives H entire outside colours. The remaining outside colours are assigned to the remaining types with H or H+1 whole colours per type. This is possible if h-1<=c and the sum over partners of (L(i,j,s)-1) is <= q-c: each pool consumes one of the c high types and L-1 low types once its partner is represented. Every complete choice of one physical vertex per partner increases exactly one type in each pool by one; hence exactly c of the q type sizes are H+1 and q-c are H. Consequently the complete-assignment double count preserves the balanced elementary symmetric single-repeat coefficient. Unlike earlier notes, the assignment of outside colours to types can vary from row to row. Use clone population t divisible by all label-pool lengths, with uniform label marginals (independent coordinates can be used for different maps). The full-fibre clique exclusion is unchanged, since every required companion map has only q types and must be injective on the companion of any accepted repeated root.

For r=a+b+1 with a,b>=2, consider roots i,j repeated a,b times. At i's a-link, the j partner has L labels, each accompanied by H whole outside colours, and at j's b-link the i partner has M labels, each accompanied by J whole outside colours. Let P,Q be the sets of outside colours assigned to these respective pools, with overlap O=|P intersect Q|. Assume L>=b and M>=a. Write C=choose(L,b), D=choose(M,a). For each choice of b labels at j and a labels at i, all singleton colours inside the group other than the two roots are legal: their slots differ from the occupied partner slots. An outside singleton is disallowed precisely when its type occurs among the chosen labels at either repeated root. Each chosen label set blocks bH or aJ colours respectively; for a colour in the pool overlap the fractions of label sets blocking it are b/L and a/M, independently because the choices occur in different physical fibres. Summing inclusion-exclusion, the exact coefficient of t^r for the ordered pair (or an unordered pair if a=b) is

    C D/(L^b M^a) * [n-2-bH-aJ+(ab/(LM))*O].

This works without common pool lengths, a common outside partition, or identical row permutations. For arbitrary singleton tails one may retain the earlier weighted matching formula with row-specific occupied sets and row-specific type pairs; no factorial factor is introduced. Different multiplicities or singleton patterns give disjoint physical edges. This is an all-rank lower construction wherever the pool feasibility constraints hold.

## Rank six: row-dependent optimization

Take n=k=10,r=6, three disjoint groups of size three and a residual source. Preserve the entire construction giving the numerator 548160 in aligned-pools-tails.md, including the balanced single-repeat terms (85,63,32), recursive internal term, and equal-two-repeat and three-two-repeat contributions. For the 2-link within each group keep row slots [[-,0,1],[0,-,1],[1,0,-]] and outside pools A0={0,1,2}, A1={3,4,5}, with remaining colour 6. For the 3-link, q=6,H=1,c=3. At each source assign one partner a three-label pool P, and its other partner a two-label pool Q. These are disjoint sets of three and two of the seven outside colours. Assign the two remaining colours to the one remaining type. For any full choice of partner representatives the six type sizes are 2,2,2,1,1,1, so its rank-three single-repeat coefficient stays 63.

For a fixed 3-link source j, write x=|P intersect A| where A is the 2-link outside pool at the partner assigned P, and y=|Q intersect A'| for its other partner. For a (2,3,1) edge the three vertices in j must choose all three distinct 2-link labels; the two vertices in its partner must choose two distinct 3-link labels in their respective pool. The singleton may use the remaining group colour or any outside colour avoiding the occupied types. In units of t^6/972 the sum over both oriented partners at j is exactly

    (36+8x)+(27+9y)=63+8x+9y.

For j=0 the incoming 2-link pools A,A' are disjoint, so x<=3,y<=2 gives 105, achieved. For j=1 and j=2 the two incoming pools are identical; disjointness P,Q forces x+y<=3 and y<=2, giving at most 89, achieved with x=1,y=2. These choices do not require shared outside maps across rows. Thus the total mixed coefficient per group is at most 283/972 and is attained by the following rows (indices local to each group):

| source | partner receiving P | P | Q |
|---|---:|---|---|
| 0 | 1 | 0,1,2 | 3,4 |
| 1 | 0 | 2,5,6 | 0,1 |
| 2 | 0 | 2,5,6 | 3,4 |

The other mixed class (3,3) is legal exactly for reciprocal three-label partner choices. A group of three with one such choice per source has at most one reciprocal pair, achieved here by {0,1}. Its coefficient is 1/3^6=1/729. This is disjoint from (2,3,1), and the simultaneous choices above attain both rowwise maxima. The total bonus coefficient per group is 283/972+1/729=853/2916.

The existing full-fibre argument applies also to these row-dependent maps. Along t divisible by six the original internal recursion and all unchanged terms yield

    (10^6-10) d(10,6) >= 548160 + 720*3*(853/2916)
                     = 14817380/27.

Therefore d(10,6) >= 1481738/2699973. This exceeds the published 54868/99999 by 302/2699973. The claim of optimality is only for the two added multiplicity patterns within the described rank-six row/pool model, not for the total Turan density, nor other choices of the 2-link maps.

The accompanying executable and actual output check the rowwise maxima, all eight row choices, explicit physical clone sets for both new patterns at t=6, balanced complete assignments, and the general overlap identity by explicit label-set enumeration. They are exact arithmetic evidence, not a Lean check. The native toolchain replay remains pending; the upstream root is still IN_PROGRESS.
