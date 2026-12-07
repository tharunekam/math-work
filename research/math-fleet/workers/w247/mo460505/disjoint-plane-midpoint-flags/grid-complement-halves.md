# Intrinsic halves of the lines and the thirteen grid complements

In either Steiner triple system of order 13, there are 28 ways to select 13 of its 26 lines with exactly three selected lines through each point. They form fourteen complementary pairs. Exactly one complementary pair has the following property. Each of its two members differs from thirteen other selections in six line positions. Those thirteen differences are exactly the thirteen grids of the local system.

The thirteen grids of each STS(13), and their use in forming a grid-dual STS(13), have been studied in *A visual representation of the Steiner triple systems of order 13*. The quadruples used here are the **four physical points outside each nine-point grid**. [Publication record](https://iris.unipa.it/handle/10447/609753)

## Choosing one intrinsic half

For each line count its disjoint partners of kind B or C as defined in [the mutual line-pencil calculation](mutual-line-pencils.md), and take as a reference the lines with count at least seven. Of the two distinguished regular halves one is strictly closer to the reference set in symmetric difference. The distances are 0 and 26 in the cyclic STS(13), and 7 and 19 in the noncyclic STS(13). This chooses a preferred regular half invariant under every local automorphism in either model.

Let s(L) count the incident planes in which a physical line belongs to the preferred half. In every mixture of local plane types,
\[
 \sum_L\min(s(L),13-s(L))\ge2926,\qquad
 \sum_L(2s(L)-13)^2\le378062 .
\]
The [direction-design proof](line-type-disagreement.md) now applies with exactly three selected lines at every point of every plane. Its exclusion of equality also applies. The intersection graph of the thirteen lines in either local half is connected: if disconnected, each component uses at least seven points, since a point has six distinct neighbors on its three lines. Two such components cannot fit on thirteen points. The total deviations sum to zero since each plane has 13 positive and 13 negative lines. These hypotheses suffice at every step in the weighted inequality and its equality analysis.

## Physical complements of the grids

The difference of a distinguished half and any of its thirteen distance-six neighbors removes three lines and inserts three. The checker also enumerates every pair of disjoint triples of parallel lines with the same nine-point union; the lists coincide. Taking the complement of each grid gives thirteen distinct four-point subsets, with four through each point in both systems.

| Local model | Pairs in 0, 1, 2 complements | Complements containing a physical line | Numbers of strong triples per complement |
|---|---|---|---|
| Cyclic | 0, 78, 0 | 0 | One in every complement |
| Noncyclic | 15, 48, 15 | 4 | Zero in ten, two in three |

Thus in the cyclic system the grid complements form the lines of a projective plane of order 3 on the same thirteen points. Its lines are four-point caps in the original Steiner system. Each of their six original pair products is distinct. At a point p of the cyclic system, each of the six physical rays through p sends its two other points to two different projective lines on p. The six unordered pairs of projective lines are exactly the six edges on the four projective lines. The three rays in the preferred regular half form a star. Its center is a distinguished projective line through p. The three other points on this distinguished line make its unique strong triangle, in the terminology of [the tetrahedron calculation](tetrahedron-first-hulls.md). The thirteen choices of distinguished line at the thirteen points are all different.

For an all-cyclic 133-point geometry, the grid complements in its 1,463 planes give 19,019 distinct four-point blocks. Every point occurs in 572 blocks. A physical pair generates a line on thirteen planes and gives exactly one block in each. Hence the new system has parameters 2-(133,4,13). Two of its distinct blocks have at most two common points. Any three shared points would generate both original planes, and within a fixed original plane different projective lines share just one point. For arbitrary mixtures the same 19,019 blocks form a regular 1-design of replication 572. For a fixed pair its number of blocks is the sum of its local multiplicities in its thirteen original planes.

Run `node grid-complement-halves.cjs` to reproduce `grid-complement-halves.json`. It enumerates the 3-regular halves directly, compares them with an independent enumeration of grids, and computes all the pair and point incidences used above.
