# A semiregular group of order 33 cannot act on S(2,6,66)

In any (133,3,13) planar space, a cyclic automorphism group of order 33 would fix exactly one point p. Its subgroups of orders three and eleven each have exactly one fixed point and, by commutation, the same one. Both act freely on the 66 physical rays at p: a preserved three-point line through p would be pointwise fixed for an odd-order element. Thus the group of order 33 acts semiregularly on the points of the local Steiner 2-design S(2,6,66). The following finite difference-family obstruction excludes this, and applies to any such residual design.

## The compulsory short orbit

Write the 66 design points as two copies A,B of Z/33, with the group adding one in both layers. A 6-block can only have stabilizer of order 1 or 3, by free action on its six points. There are 143 blocks. Consequently at least one orbit has length 11. The eleven blocks in such an orbit are pairwise disjoint: each is a union of two entire three-orbits, and distinct blocks cannot share two points. They already cover all 66 points, so a second short orbit is impossible. The representative must contain one three-orbit from each layer, since otherwise its translates would all lie in a single 33-point layer. Choose coordinates independently in A and B so that its two triples have indices 0,11,22. There remain four full block orbits.

The signed within-layer differences ±11 have been covered in both layers. The three cross-layer differences 0,11,22 have likewise been covered. Every full starter must therefore have six distinct residues modulo 11. It must use distinct unsigned within-A differences, distinct unsigned within-B differences, and distinct signed B-minus-A differences. For the four starters together all 15 allowed unsigned A differences, all 15 B differences and all 30 cross differences must occur exactly once. These conditions are equivalent to pair uniqueness and complete pair coverage after cyclic development.

Let k_i be the A-layer sizes of the four starters. Every point occurs in 13 blocks, one from the short orbit, hence sum k_i=12. All fifteen remaining A-difference classes must occur once, giving sum binom(k_i,2)=15. Up to order, the only possibilities are 1,3,4,4 and 2,2,3,5. Swapping A and B exchanges them, so the first suffices.

## Two exhaustive searches

The verifier constructs all three required starter pools by direct subset enumeration, keeping a single canonical translate of the A-part with 0 present. A valid A-part has no nontrivial translation period: its size is 1, 3 or 4, and the only possible periodic 3-set would contain a forbidden difference 11. Each admissible B-part is then enumerated in the remaining residues. The resulting pools for A-size 1,3,4 contain 5,580, 70,380 and 44,820 distinct starters.

The first search normalizes the size-one starter further by simultaneous multiplication by a unit modulo 33 and translating the B-layer by a multiple of 11. Both transformations preserve the short-block family. There are 93 representatives and their images cover all 5,580 starters. The search selects the blocks in sizes 1,3,4,4. It finds 14,021 disjoint first pairs and 317 compatible choices of the third block, and no fourth block completing the required differences.

The reverse search uses all 5,580 size-one representatives, with no multiplier or relative-phase quotient. It independently pairs disjoint six-difference A-masks of the two size-four blocks and demands that their missing three differences occur on a possible size-three block. There are 30 possible A-mask splits. After fixing the size-one block this gives 332,580 disjoint size-1/4/4 triples with the required A split. A direct lookup for the unique remaining difference mask finds no size-three starter. The full receipt records both searches.

Run `node verify.cjs` and compare standard output with `receipt.json`. The argument excludes a semiregular C33 on any S(2,6,66). It makes no assertion about other possible order-33 actions on a standalone residue design.

## Consequence for the 133-point system

With the separate exclusions of order 13, the two groups of orders 21 and 57 and the two dihedral groups, the only intransitive full automorphism groups still possible are the trivial group, C2, C3, S3, C7, C11 and C19. Their respective numbers of point orbits are 133, 68, 45, 24, 19, 13 and 7. Hence the order is at most 19, and there are at least seven point orbits. The separate regular-C133 case is still being tested.
