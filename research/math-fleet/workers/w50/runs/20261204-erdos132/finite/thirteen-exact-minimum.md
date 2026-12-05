# Exact minimum at thirteen sites via nine-site cores

**Claim.** Every thirteen-point planar set determines at least three distances of multiplicity at most thirteen. The hexagram-with-centre example has exactly three. This proof uses the published complete lists of nine- and ten-site patterns and their rigid algebraic realizations. Its two finite searches have exact executable receipts. A complete Lean formalization of the geometric classifications remains outstanding.

If at least eight distances occur, at most five can have multiplicity fourteen or greater, since six such distances would need 84 of the 78 edges. At six or fewer distances, the ten-site six-distance classification and growth replay find a minimum of three. If exactly seven lengths occur and at most two are rare, exactly five counts are at least fourteen, leaving at most eight edges for the other two lengths. If either rare class can be covered by at most three vertices, removing those vertices leaves a ten-site six-distance core. All 10,049 seven-distance thirteen-site core extensions have at least three rare lengths.

For the remaining case each rare graph has four edges forming a matching. Otherwise a colour has at most three edges or has two adjacent edges that can share a cover vertex. Both conditions give a three-vertex cover. The common lengths have multiplicity fourteen each. Write M and N for the two rare matchings.

## Choosing the nine points

Independently delete one endpoint of each edge of M. For each of the sixteen choices, let X be the number of N edges remaining. If t,u,v are the numbers of N edges with respectively two, one and zero endpoints outside M, then t+u+v=4, 2t+u≤5 and t≤2. An N edge between two vertices covered by M joins different M edges, since one pair of sites has just one distance. Its probability of surviving is one quarter. Hence

    E[X] = t + u/2 + v/4 = 1 + (3t+u)/4 ≤ 11/4.

The expectation is at least one. Switching the deletion on one M edge changes X by at most one, since each endpoint belongs to at most one N edge. The sixteen choices form a connected cube. If one of its values is zero and another is at least three, an intermediate choice has value one or two. In the other cases the expectation bounds give the same conclusion. Thus some nine-site subset avoids M and realizes N as a matching of exactly one or two edges. The finite checker independently verifies this implication for all 109,600 choices of N after fixing M on thirteen labelled vertices.

## Exhausting those nine-site configurations

Of the 635 nine-site six-distance patterns in the pinned classification, exactly 470 have a colour that is a matching of size one or two. Neither flexible pattern (124 or 520) qualifies. The selected solutions comprise 470 algebraic orbits, with sum of field degrees 528. Of the patterns, 37 use five colours and 433 use six. The criterion only restricts the nine-site core. Each of the four deleted points must meet its own distinct retained M partner at the same previously missing length.

For an added point, three equal distances to core sites determine its circumcentre. Otherwise each new length occurs at most twice, and M occurs just once. If k old lengths occur, then at most 2(7−k)−1 of the nine incidences can have new lengths. For every remaining subset of the required size the program checks that it contains a chosen noncollinear triple. Enumerating all old lengths to that triple fixes the new point by two linear equations. Exact field arithmetic tests the distances back to all nine core sites. No selected core required a collinear exceptional branch.

The independent implementation rebuilds all core Gram tables and checks each field inverse. Across all selected cores it found 4,947 candidate sites. Grouping by a missing label with exactly one incidence at each of four new points yielded 12,863 four-site choices. Of these 1,129 used exactly seven lengths, with that missing colour occurring only on four edges to distinct retained partners. None had the required histogram `[4,4,14,14,14,14,14]`. The resulting minimum is therefore three. The explicit upper witness has counts `[24,18,15,12,6,3]`.

The earlier six- and seven-colour ten-core replay is in `receipts/thirteen-seventh-independent.json`. The four-edge matching audit and the full 470 per-orbit receipts are in `receipts/thirteen-matching-nine.json`. Run `node checks/independent_thirteen_matching.mjs /path/to/seven-distances result.json`. The source data are `certificates/L9.json`, `fifteen/solutions9.json`, `data/L10.json` and `data/solutions.json` from A. Amit and Claude, *The largest planar seven-distance sets*, revision `2291ca086a40cbe91af37edcaaa608d5d0b4cab1`. The published independently derived finite and flexible realizations are the geometric inputs. The result is not recorded as a Lean upstream proof.
