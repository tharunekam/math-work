# Exactly which cells can fail to extend three five-edge bipartite matchings?

Let B, C and D be three matchings, each having at least five edges, on arbitrary row and column sets. Call a cell bad when it cannot be supplemented by one edge of each matching to produce four pairwise disjoint edges. A cell may belong to any of the matchings.

**Theorem.** There are at most two bad cells. When two exist, their rows and columns are both different. Consequently any three distinct candidates for the first color guarantee a full rainbow, even when the candidates share endpoints. Two candidates can fail even if they form a matching. In particular the matching sizes (3,5,5,5) suffice without any overlap condition on the last three colors.

If one color has at least six edges, every cell extends. Deleting the row and column of the chosen cell leaves at least four edges in that color and three in each other color, which rules out the three-color obstruction below. Thus a single bad cell already forces all three sizes to be exactly five. In particular (1,5,5,6) always suffices.

## Three-color obstruction

Three bipartite matchings of size at least three with no full rainbow consist, up to rearranging colors and relabeling, of two copies of an identity matching P on three rows and three columns and a derangement Q on the same board.

To prove this, take three edges from each color. The three-matching theorem of [math-work #485](https://github.com/tharunekam/math-work/pull/485) forces two of the selected triples to coincide. Write P for this repeated triple. Every edge of the third color must meet two different edges of P, since otherwise two disjoint P-edges in the first two colors extend it. Its row and column therefore belong to the board of P and it cannot be a cell of P. The whole third matching is a derangement of that board. An extra edge in either of the first two matchings would use a row and a column outside the board. It could be combined with any two disjoint edges from the remaining copy of P and the derangement. Thus the three whole matchings have size exactly three.

There are two possible derangements, interchanged by relabeling. The independent verifier also proves the three-edge classification by exhausting all bipartite patterns on nine rows and nine columns, sufficient to encode any nine labeled edges. Fix the first matching to the identity on three cells. For each of the 42,336 second matchings, remove all cells which can extend a disjoint pair from the first two colors. Exactly six ordered choices of the second and third matchings fail. These are precisely the two derangements in the three possible placements relative to the fixed matching.

## Classification after one bad cell

Fix a bad cell and call it (0,0). Delete its row and its column. Each five-edge matching retains at least three edges. The three-color obstruction shows that each retains exactly three and that the survivors use a common three-row, three-column board. Write I for its rows and J for its columns. Two colors have identical surviving matchings P; the last has a derangement. Each color h has two exterior edges of the form (0,X_h) and (Y_h,0), where X_h is outside J and different from 0, and Y_h is outside I and different from 0.

Consider a second cell f.

* If its row or its column is missing from any of the three matchings, that matching loses at most one edge. The other two lose at most two. The three-color obstruction therefore guarantees an extension.
* If its row lies in I and its column lies in J, choose (0,X_1) from the first matching and (Y_2,0) from the second. The third color has a surviving interior edge after deleting the row and column of f. These three choices and f are disjoint.
* If exactly one coordinate of f is interior, two common edges of P survive in the first two colors. Select one for each. The two exterior edges of the third color are disjoint, so at least one avoids the exterior coordinate of f. It also avoids its interior coordinate and both chosen P-edges.
* Otherwise a bad f must have a row and column present in all three colors and outside I and J. The possible rows are 0, and a common Y if all three Y_h coincide. The possible columns are 0, and a common X if all three X_h coincide. At (0,X) or (Y,0) the first matching alone loses just one edge. Only (0,0) and (Y,X) can fail. The latter exists as a bad cell precisely when both equalities of exterior labels hold, since deletion at (Y,X) then leaves the same three-color obstruction as deletion at (0,0).

Thus two bad cells give a unique configuration up to permutations of colors and labels. On rows and columns 0 through 4 take the two repeat colors to be the identity on 1,2,3 together with (0,4),(4,0). For the third color replace that identity by the three-cycle and keep both exterior edges. Both (0,0) and (4,4) fail. This realizes sharpness for a first color of size two.

For matchings of size at least five, pairwise distinctness improves the bound to **one** bad cell because the two-bad configuration has two identical full matchings. The one-bad case with pairwise distinct colors occurs by changing one exterior row label in one of the repeated core colors. A further consequence applies when the three five-edge matchings share their five rows and five columns. A failed cell would force all exterior row labels equal, and all exterior column labels equal, so two whole matchings would coincide. Thus any single first cell extends three pairwise different perfect matchings on a common 5 by 5 board.

## Arithmetic application

If the three large colors have pairwise intersections of size at most two, then **every** initial cell extends. Delete the chosen row and column and retain any three surviving edges per color. These triples must be pairwise different, so the three-color theorem gives the required rainbow. In the prime-donor assignment for Erdős 687, the arithmetic overlap estimate of [math-work #486](https://github.com/tharunekam/math-work/pull/486) bounds intersections by one under its spacing condition. Thus (1,5,5,5) suffices in that setting. This corollary concerns the local assignment of four donors.

The equal-size corollary belongs to the family of questions about full rainbow matchings studied by Aharoni and Berger. The principal statement here classifies individual failed extensions and permits three arbitrary first-color candidates. For background see [Representations of Large Matchings in Bipartite Graphs](https://doi.org/10.1137/16M1062958).

## Reproduction and scope

Run `node verify.mjs`. The verifier checks the full three-color obstruction, then normalizes the two derangements by conjugacy and runs all 25 independent row and column equality patterns for the exterior labels. Label 7 represents an arbitrary off-support coordinate. Two independent tests agree on every one of the 1,600 candidate cells. It then tests all 1,041,600 combinations of three distinct candidate cells, including candidates that share endpoints. On a shared five-by-five board it also checks all 14,400 ordered triples up to normalizing the first perfect matching. Exactly 60 have two failed starting cells. The remaining 14,340 have none.

`FiveEdge.lean` expresses existence by actual edge indices. It checks the exact obstruction in each normalized board, deduces the three-candidate conclusion, and transports positive witnesses to arbitrary bipartite labels under the displayed coordinate equations. The preceding mathematical argument supplies the reduction of arbitrary failures to a normalized board. The electronic Lean checker reports separately on its three named declarations. This is a subsidiary result for the Erdős 687 research program.
