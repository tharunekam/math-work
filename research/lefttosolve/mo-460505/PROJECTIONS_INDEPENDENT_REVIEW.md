# Independent review of the direction designs

**Verdict.** The local projection argument and its 48-fold pair multiplicity are valid. An independent exhaustive search excludes each of the three supplied Steiner designs as the direction design at any point of the proposed 133-point space. Using Krčadinac’s classification of the designs admitting an order-13 automorphism, this rules out order 13 globally. A direct counting argument below excludes order 5. The remaining possible prime divisors of the automorphism-group order are 3, 7, 11 and 19.

This review covers the arguments in the draft `DIRECTIONS.md` with SHA-256 `3c81178bf0bc87914e979809f2493196de9820a9a433f4cb77bfd9b06722e1f6`. Its assumption is an STS(133) whose triangle hulls all have 13 points. Existence remains unsettled.

## Projection and pair coverage

The 66 lines through the chosen root are its directions. The six directions in each root plane constitute a block. The pair of intersecting lines underlying two directions spans a unique plane, giving a Steiner 2-design on the directions. A plane missing the root has at most one point in each direction because line closure would put the root into a plane with two such points. Its projection therefore has size 13.

A direction in the projection belongs to a chosen root plane precisely when its unique preimage belongs to that plane. Two common points of distinct planes give their full three-point line in the intersection, and any point outside that line in the intersection would generate both planes. Every projected 13-set consequently meets each block in 0, 1 or 3 directions. For two fixed directions, the four endpoint pairs yield lines off the root. Each such line has thirteen incident planes, of which precisely one contains the root. No two endpoint pairs yield the same external plane, by injectivity of projection on that plane. This gives 48 external planes for the chosen pair, counted as planes even if two have identical projected sets.

## Independent exhaustive search

I read the three block lists directly from `local-designs.des`, SHA-256 `b6650e1604d2efeb0680138a2fd7e041f4ac0b83ec577e2b1a4e7da0639cce16`, using the six-integer block records in each design. Each design has 143 blocks of six points, all on the labels 1 to 66. All 2,145 unordered pairs of labels occurred exactly once in each design.

The separate Python search began with selected labels 1 and 2. At each node it rejected any block with more than three selected points and barred additional points of each block that already had three selected points. If some block had two selected points, the search branched on every permissible third point of the block having the fewest available choices. If every block met the selected set in 0, 1 or 3, the algorithm accepted a size-13 set, branched on every permissible addition to a set of size at most six, and pruned sizes seven through twelve. This last pruning is valid because those selected points already form a sub-STS of any possible final STS(13), and a proper sub-STS of size $f$ satisfies $2f+1\le13$. The implementation allowed repetition across paths and used no exclusion ordering between sibling branches. Zero completions were found in all three designs.

| Input design | Admissible sets through 1 and 2 | Elapsed seconds |
| --- | --- | --- |
| 1 | 0 | 50.39 |
| 2 | 0 | 53.53 |
| 3 | 0 | 40.37 |

Every direction pair must occur, so these three failures exclude all three designs without any assumption that an automorphism of a local design extends to the whole space.

## Global automorphisms

A nonidentity automorphism has a proper closed fixed set. The subsystem bound and the plane counts already checked in the involution review give fixed-set sizes 0, 1, 3 or 13. With order 13, point orbit counts force size three. A fixed point defines a direction design, and the induced action has order 13. Trivial action on all its directions would fix both other points of each three-point line, since a permutation of order dividing 13 cannot interchange its two remaining points. Assuming the cited classification of these local designs, the independent search then excludes this global order.

I also generated the subgroups from the two supplied permutations in each of the three data records. Each generated subgroup has order 39. Its unique Sylow 13-subgroup has a singleton orbit at label 1 and five orbits of size 13 beginning at labels 2, 15, 28, 41 and 54. In every one of the fifteen individual orbit tests, 39 design blocks intersect the chosen orbit in exactly two points. Thus the paper's small check gives the same contradiction when using the stated full automorphism groups from the classification. Among 1,463 global planes the count of invariant ones is 7 modulo 13, hence is at least seven. Every invariant plane is disjoint from the three fixed points, because its action must be a single 13-cycle. Projection at a fixed point would make its direction set a single 13-orbit.

Order 5 can be excluded without invoking automorphism-group tables. A nontrivial order-five automorphism of an STS(13) would fix three points by the fixed-set bound and congruence modulo five. Its two moved orbits $A,B$ each have size five. At a fixed point, the five other lines give a pairing of moved points that commutes with the action. A pairing within $A$ would pair all of $A$ internally by equivariance, which is impossible because $A$ has odd size. The same holds for $B$. Thus all 15 lines meeting the fixed line at just one point join $A$ to $B$. The remaining ten lines form two orbits of length five. There are ten within-$A$ pairs still to cover. An orbit of triples wholly in $A$ covers fifteen, an orbit of type $AAB$ covers five, and any other orbit covers zero. Hence both orbits must be of type $AAB$, leaving every within-$B$ pair uncovered. An STS(13) therefore admits no automorphism of order five.

In the proposed 133-point space an order-five element would fix three or thirteen points, including a pointwise fixed line. The thirteen planes through this line contain at least three invariant planes by counting modulo five. Each invariant plane must be pointwise fixed by the preceding paragraph. Two different such planes already contain more than thirteen fixed points, a contradiction. For an arbitrary prime-order element, its prime divides one of 133, 132, 130 or 120. Combining these divisibilities with the exclusions of 2, 5 and 13 yields the stated list.
