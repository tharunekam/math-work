# An invariant two-colouring on the 66 lines through every point

In a full (133,3,13) geometry, the automorphism group fixing any physical point cannot act transitively on its 66 physical lines. In fact those 66 lines admit a canonical partition into **two odd-sized subsets**. Every 2-subgroup fixing the point fixes at least one line in each subset. The full automorphism group also has at least two odd-sized orbits on the 2,926 physical lines. The conclusion concerns automorphisms of the physical geometry. An abstract direction design can have additional automorphisms.

## A balanced selection internal to every Steiner triple system of order 13

Let T be any STS(13). For distinct a,b, let L be their unique line. At each point a, the map sending an outside point x to the third point on ax is an involution. Outside L the involutions at a and b give two perfect matchings on ten points, with no common edge. Their union is an alternating 10-cycle or a 4-cycle and a 6-cycle. Call the pair *split* in the second case. The two possibilities follow from the fact that every component is an even cycle of length at least four.

For each local line let s be the number of split pairs among its three point pairs. Let d(v) count split pairs incident to v. First select every line on which s is odd and every line whose three d-values all equal 3. Let c(v) count the selected lines through v at this first step.

The final selection uses the following intrinsic rule.

* If exactly thirteen local lines have s = 3, select those thirteen lines.
* Otherwise select lines whose sorted triple of c-values is (0,2,5), (2,2,2), or (3,3,5), together with lines of signature (2,3,3) on which s = 0.

**Every STS(13) has exactly three finally selected lines through each point, and thirteen selected lines altogether.** The executable finite proof in `verify.cjs` enumerates every system up to fixing the six labeled lines through one point. Any STS(13) can be relabeled so these lines have the form {12,2i,2i+1} for i from 0 through 5. The other 60 pairs must be covered exactly once by 20 of the 160 transversal triples. The recursion chooses an uncovered pair with fewest live triples and branches over all of them. The check visits 1,075,941 nodes, reaching 115,200 labeled completions. On every completion it computes the rule above and checks all thirteen point degrees individually.

| Numbers of local lines with s equal to 0, 1, 2, 3 | Normalized labeled completions | Selected local lines | Selected at each point |
| --- | ---: | ---: | ---: |
| (8,12,6,0) | 99,840 | 13 | 3 |
| (13,0,0,13) | 15,360 | 13 | 3 |

## The parity obstruction

For each ambient physical line L let n(L) count incident planes in which the rule selects L. Each pair of rays through a fixed point p determines one of its root planes, and each root plane contains six rays. Thus p lies in C(66,2)/C(6,2) = 143 planes. Double counting selected plane-line flags through p gives

`sum of n(L) over the 66 lines through p = 3 × 143 = 429.`

The number of odd entries in this sum is odd. Its complement within 66 entries also has odd size. The parity of n(L) is defined using incidence alone, so every automorphism fixing p preserves these two nonempty odd-sized sets. A 2-group acting on an odd-sized set has a fixed element. In particular a putative point stabilizer transitive on the 66 directions of its root design cannot lift as such to the ambient geometry.

There are 133 × 143 / 13 = 1,463 planes and 133 × 66 / 3 = 2,926 physical lines. The sum of n(L) over all lines is 13 × 1,463 = 19,019, also odd. The two global parity classes are therefore both odd-sized. Each must include a line orbit of odd size for any automorphism group.

## Independent order test on the previously published physical tables

In the ambient Steiner quasigroup write t_a for the permutation fixing a and interchanging the other two points on each line through a. For a physical pair a,b the common line has three points and lies in (133−3)/(13−3) = 13 planes. Outside their common line these planes partition the remaining 130 points into thirteen ten-point sets. Write t for the number of these planes where the pair splits. The product of the two involutions has 2t cycles of length 2, 2t+1 cycles of length 3, and 26−2t cycles of length 5. Its order divides 30.

Two complete root pencils at a and b already determine both involutions. The verifier reads the exact physical rooted STS tables reconstructed from the earlier 111-root/eight-exterior and 108-root/ten-exterior witnesses. For every one of the 24 cross-direction endpoint pairs in the first table, and all four in the second, the alternating matchings outside their common root plane include a component of length outside {4,6,10}. For example, the 111-root table at physical points 2 and 3 has component lengths 10, 10, 100 on these remaining 120 points. Explicitly, applying t_3 after t_2 thirty times sends point 17 to point 76. These exact choices of physical lines cannot extend to a full ambient geometry. Other local completions of the projected root blocks remain a separate possibility.

Run `node verify.cjs` in this directory to regenerate `receipt.json`. The verifier uses JavaScript exact-cover enumeration and the prior deterministic physical-line builder. The global incidence and parity deductions are given above. The unrestricted existence problem stays open.
