# Small blocks for the exterior action of thirteen plane centers

Let P be a physical 13-plane in a putative (133,3,13) geometry. Its thirteen point translations act transitively on its 120-point complement U, by the [exterior expansion theorem](../plane-complement-matchings/exterior-expansion/README.md). A block system here is a partition of U preserved by those translations.

**Theorem.** Every proper nonsingleton block system has block size 2, 3, 4, 6 or 8. Each block is stabilized by at most one of the thirteen generators, and those generators have thirteen different images of each block. For blocks of size three, a pair of points in the same block cannot lie in any physical plane meeting P in a line.

If N physical planes are noncyclic, at most floor(27N/80) physical planes admit an eight-point block system. Even when all 1,463 planes are noncyclic, this allows at most 493 planes. These statements about the exterior action leave the unrestricted existence question open.

## Quotients of a marked pencil

For a line L of P, the twelve planes Q other than P through L partition U into twelve ten-point parts Q minus L. The three translations centered in L preserve and act transitively on each part. The [colored-pencil computation](../plane-complement-matchings/README.md) supplies the two local models and the original transitivity result.

Project each transitive ten-point part to the proposed block partition. Its image is an orbit of the three translations. The equal fibers show that its size divides ten. In fact each image has size one, five or ten. On either nonsingleton image the three generators take each point to three distinct values. Five-point images exist on precisely six marked lines of the noncyclic plane and none of the cyclic plane. Three flags have generator fixed-point profile (1,1,1) on their projected five points. The other three have profile (1,1,3), up to reordering. Each five-point projection has a unique partition into pairs.

The companion checker verifies these statements on all 52 marked model lines. An index-two partition gives a nonzero three-bit pattern recording which generators interchange its two parts. Propagating all seven possibilities over the connected colored graph yields none. For an index-five partition, the partner map inside each pair is a fixed-point-free involution commuting with the three generators. Its value at one chosen vertex determines it everywhere. The checker tries every other initial vertex and tests consistency, involutivity, absence of fixed points, and the three induced permutations. The ten-point case uses the original permutations directly.

## The number of stabilized blocks

Suppose there are m blocks of size b. For each quotient vertex B let F(B) be the centers of P whose translations stabilize B. If distinct a and c belong to F(B), the pencil orbit through B for their line cannot have size five or ten: the two generators agree at B. Its orbit is therefore a singleton, so the third center of the line also fixes B. Consequently F(B) is closed in P. Its possible sizes are 0, 1, 3 or 13 by the two local tables. Size 13 is excluded by transitivity on the nontrivial partition.

The generators outside F(B) move B to pairwise different blocks, by the same pencil test. Thus m is at least 1+13−3=11. Write s(L) for the number of quotient vertices fixed by all three centers of L. The remaining orbits have size five or ten, so s(L) is at least the least nonnegative residue of m modulo five. Summing s(L) over all 26 lines counts precisely the quotient vertices for which F(B) is a line, each once. It follows that

    26 (m mod 5) ≤ sum_L s(L) ≤ m.

Combining this with m ≥ 11 and mb = 120 gives the stated list. In particular b is smaller than ten. A block fixed by all centers of a line would be a union of that pencil's original ten-point parts, which is impossible. Now every F(B) has at most one element, and the thirteen generator images are pairwise different. For b=3 the five-point image is impossible because every contributing ten-point part meets its five quotient blocks in pairs. This proves the assertion about pairs in a common triple block.

## The fifteen-block case

For b=8 the quotient has fifteen vertices. Each generating involution has a positive odd number of fixed points, and their fixed sets are pairwise disjoint. Either all thirteen have one fixed point, or one has three and the other twelve have one. Write G0 and G1 for the respective numbers of physical planes of these types, choosing one octuple partition per eligible plane.

Every line L has a five-point and a ten-point quotient orbit. The only alternative, three five-point orbits, would give at least three fixed points to each of its three generators. On any line avoiding the potential three-fixed-point center, the five-point orbit therefore has profile (1,1,1). Call this an ordinary line for the selected plane. Its five quotient blocks cover forty original points, comprising four ten-point parts. The corresponding four flags (Q,L) all have the (1,1,1) quotient. The other eight ten-point parts map bijectively to the same ten-point orbit, so they have isomorphic colored actions. Either all eight or none of them admit the (1,1,1) projection.

For a physical line L let d of its thirteen incident planes have a (1,1,1) marked flag. If P is a plane for which L is ordinary, deleting (P,L) leaves either four or twelve such flags. The table gives the nonzero maxima for the number e of eligible choices of P.

| d | 4 | 5 | 12 | 13 |
|---|---:|---:|---:|---:|
| e | 9 | 5 | 1 | 13 |

In every case 4e ≤ 9d. The sum of d over all physical lines is 3N by the marked-table enumeration. Each G0 plane has 26 ordinary flags, and each G1 plane has 20 because six lines contain its exceptional center. Thus

    104 G0 + 80 G1 ≤ 27 N.

In particular at least 970 physical planes have every proper exterior block of size at most six.

## Reproduction

Run `node exterior-permutation-blocks.cjs` in this directory and compare its stdout with `exterior-permutation-blocks.json`. The checker imports the existing two tables from `pasch-cone-fillings.cjs`, verifies all marked projections and all closed subset sizes, and checks the integer bounds.
