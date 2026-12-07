# Order statistics for a positive cube grid

Assume that a completed additive 3 by 3 grid of nine distinct positive integral cubes cannot contain a 2 by 3 or 3 by 2 rectangle whose six cube roots are at most H = 100000. The parent atlas proves this hypothesis for raw integral strips, including their integral rescalings. This certificate uses that hypothesis. Its new conclusions concern the ordered roots of a hypothetical complete grid.

Write C_ij = r_ij^3 = A + U_i + V_j, sorting the rows and columns so that A > 0, U_1 = V_1 = 0 and both shift sequences are strictly increasing. Write b_k for the kth smallest of the nine roots. The bounds proved here are b_2 >= 4151, b_5 >= 81001 and b_7 >= 100001. If four roots are at most 79559, they fill a 2 by 2 rectangle.

## Four and five small cells

A lower ideal contains every cell weakly above and weakly to the left of each of its cells. The cells occupied by the k smallest cube values form a lower ideal. The six roots of the first two rows cannot all be at most H, so r_23 > H. Applying the same argument to the first two columns gives r_32 > H.

A mixed quartet (a,s,t,d) has a^3+d^3=s^3+t^3, with 0<a<s<t<=T and d>H. The sorted middle roots may occur in either order in the square. The four-cell lower ideals have row lengths (2,2), (3,1) or (2,1,1). For (3,1), the equality C_11+C_23=C_13+C_21 supplies a mixed quartet. Transposition proves the same for (2,1,1).

The five-cell ideals have row lengths (3,2), (3,1,1) or (2,2,1). Each forces two mixed quartets of a specific kind.

* For (3,2), use C_11+C_23=C_13+C_21 and C_12+C_23=C_13+C_22. They share precisely their maximum root and one middle root. The six grid cells involved have six distinct roots. Transposition covers (2,2,1).
* For (3,1,1), use C_11+C_23=C_13+C_21 and C_11+C_32=C_12+C_31. Only the minimum root appears twice. The seven grid cells have seven distinct roots.

At T = 81000 the two programs recover the same 203 mixed quartets, listed in mixed_quartets.csv in increasing (t,s,a,d) order. There are zero compatible pairs of either kind. The smallest t is 79560, attained by (260,79235,79560,100035). Therefore every four-cell ideal with all roots at most 79559 has shape (2,2), and no five-cell ideal can have all roots at most 81000. The first mixed quartet only demonstrates the exact limit of the single-quartet test.

The intervals in both enumerations are inclusive where equality allows a positive root. Write L=(H+1)^3 and M=T^3+(T-1)^3. Every quartet has L<s^3+t^3<=M and L<=d^3<M. The sorted-sums oracle enumerates the two middle roots, then all (a,d) with a^3+d^3<=M, and intersects the exact integer sums. Its 26-bit residue bitset only skips sums absent from the sorted table. The second oracle tests d^3<s^3+t^3 individually after filtering modulo 15561, then looks up the difference in a table of exact positive cubes. The first oracle indexes shared roots, while the second compares each unordered pair of quartets. All integer arithmetic on cube values, differences and sums is below 2^53.

## Second-smallest root

Every positive difference G between two row shifts, or between two column shifts, has three disjoint positive cube representations as y^3-x^3. At least one upper root y exceeds H, because otherwise the corresponding whole strip would have height at most H. Thus G >= (H+1)^3-H^3 = 30000300001.

The smallest root a is r_11. The second-smallest b is either r_12 or r_21. Its gap G=b^3-a^3 consequently has two further representations in which both lower roots exceed b. To check b<=6000, enumerate every a<b with G>=30000300001. Set h=y-x. One has h^3<G and
     
    G = h(3x(x+h)+h^2),      (4G/h-h^2)/3 = (2x+h)^2.

For an upper root y>=H+1, one also needs G>=(H+1)^3-(H+1-h)^3. Since h<b<=6000<H, this bound increases with h. The only possible high-root widths are 1 through 7. The program checks them exactly, then uses the displayed square criterion for all remaining widths. It verifies the two extra pairs are disjoint. In increasing order of their lower roots x, their upper roots increase because y^3=x^3+G, so the larger upper root must exceed H.

Only the following triples survive through b=6000.

| b | G | Three ordered pairs (x,y) |
|---:|---:|---|
| 4151 | 71043164647 | (784,4151), (8137,8480), (153886,153887) |
| 5659 | 81843882211 | (4632,5659), (16722,16819), (165170,165171) |

These are admissible first pairs for this necessary-condition test. Neither triple is asserted to extend to a complete grid. Every width, gap and tested square integer fits below 2^53. The square-root operation proposes an integer, which the program verifies by multiplication.

## Six or seven small cells

Every seven-cell lower ideal contains a 2 by 3 or 3 by 2 rectangle. Hence b_7>=100001. If six cells have roots at most H, their ideal is (3,2,1), since the other six-cell shapes already contain a full strip. The two roots r_13 and r_31 are distinct and at most H. The identity C_33=C_13+C_31-C_11 then gives r_33<=floor(cuberoot(H^3+(H-1)^3-1))=125991.

## Replay

Run the following commands with Node.js, one at a time.

~~~sh
node mixed_sum_intersection.cjs
node mixed_residue_sieve.cjs
node second_root.cjs
node mixed_sum_intersection.cjs --quartets | cmp - mixed_quartets.csv
node mixed_residue_sieve.cjs --quartets | cmp - mixed_quartets.csv
~~~

receipt.json records the counts, endpoint quartets, and SHA-256 digests of the two independent mixed-quartet exports. No external packages or remote services are required.
