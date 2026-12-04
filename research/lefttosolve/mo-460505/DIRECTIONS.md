# A necessary projection design at 133 points

Suppose an STS on 133 points has 13-point hulls for all noncollinear triples. The following two restrictions complement the involution obstruction. None of the three Steiner 2-designs S(2,6,66) in Krčadinac's order-13 classification can be the directions at a point. The full geometry's automorphism group has no elements of order 5 or 13. Combined with the fixed-set count and odd-order result, this leaves only 3, 7, 11 and 19 as possible prime divisors of its order. The existence of the full geometry remains unresolved.

## Projecting a plane

Fix a point c. Its 66 incident lines are called directions. A plane through c gives a block of six directions, because its other twelve points occur in pairs on the lines through c. Each pair of directions spans exactly one plane, so this local design is S(2,6,66), with 143 blocks. A plane P missing c projects injectively to its set X of directions: two points projecting to the same direction would force c onto their shared line in P. Thus X has 13 members.

A block B corresponds to a plane Q containing c. The points of X inside B are precisely the projections of P∩Q. Distinct planes may meet in zero points, one point or a common line. Indeed, two common points give their whole line; a third point off that line would generate both planes. Hence every block meets X in 0, 1 or 3 points.

Every pair of directions u,v must occur in such a projection. Select one point different from c on each direction, and let L be the line they determine. Exactly one plane through L contains c. There are 13 planes through L, by partitioning the other 130 points into groups of ten. Any of the other twelve supplies the required example of X. In fact each pair of directions occurs in 48 projections counted with multiplicities: there are four choices of the two endpoints and twelve planes for each. Injectivity of the projection on a single external plane rules out multiple counting of a plane across endpoint choices.

## Testing the three classified local designs

Vedran Krčadinac classified the S(2,6,66) designs admitting an automorphism of order 13 and distributed their three block lists. We use his enumeration as external input; it does not classify local designs without that symmetry.

- [Author's classification summary and data links](https://web.math.pmf.unizg.hr/~krcko/results/steiner.html)
- [Author's three designs in GAP DESIGN format](https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-66-6-1.des)

For each design it suffices to test labels 1 and 2, since *every* direction pair must occur in a projection, regardless of symmetry or labelling. On the input file with SHA-256 `b6650e1604d2efeb0680138a2fd7e041f4ac0b83ec577e2b1a4e7da0639cce16`, none has a 13-set through these two points meeting every block in 0, 1 or 3 points.

| Design in the data file | Search nodes | Admissible set through 1,2 |
| --- | ---: | --- |
| 1 | 162,842 | None |
| 2 | 161,022 | None |
| 3 | 163,459 | None |

The search retains chosen and excluded points. A block with three chosen points bars all its other members. A block with two chosen points must acquire exactly one of its remaining available members, so all such choices are explored recursively. A block with four chosen points is impossible. If no two-point block requires completion and the current set has fewer than 13 members, the search branches over all available extensions. Size, availability and saturated blocks are the only prunings. Thus exhausting the tree rules out every possible projection containing the two anchor points. The accompanying script verifies all 2,145 pair multiplicities in each input, compiles the enumerator and reproduces the results.

```sh
python3 check-projections.py
```

## Global order 13

For any nonidentity automorphism the fixed-point set is proper and line-closed. The subsystem size calculation in the involution note uses no special property of order two: its possible sizes for an arbitrary nonidentity automorphism are 0, 1, 3 and 13. For order 13, counting point orbits forces f≡133≡3 modulo 13; exactly three points are fixed, forming a line. At any of the fixed points c the induced action on the 66 directions has order 13. Otherwise all directions there are individually preserved, and a permutation of order dividing 13 fixing c must act trivially on the two remaining points of each direction. That would fix the universe. Consequently the local design would be one of the three just excluded.

There is also a smaller finite check for the order-13 corollary, independent of the anchored search. There are 1,463 ambient planes, so at least seven planes are setwise invariant modulo 13. Each stable plane is disjoint from F: if the action on it were trivial it would have 13 fixed points, and a nontrivial permutation of order 13 on 13 points fixes none. The projection of any such plane at a fixed point would be a single orbit of thirteen directions. Each of the three published designs has full automorphism group of order 39 and hence a unique Sylow 13-subgroup. In the author's numbering its nontrivial point orbits have least elements 2, 15, 28, 41 and 54. For each of these fifteen checks the intersection histogram with the 143 blocks is 39, 52, 39, 13 at sizes 0, 1, 2, 3 respectively. In particular every candidate orbit has 39 forbidden two-point intersections.

## Global order 5 and remaining primes

An order-five automorphism must fix 3 or 13 points, by the same list and the congruence f≡133 modulo 5. The fixed set is a line or a plane. Choose a pointwise-fixed line inside it; its 13 incident planes include at least three invariant ones by orbit counting. Each invariant plane has its entire STS(13) fixed, since the two STS(13) isomorphism types have full automorphism-group orders 6 and 39. This puts at least two distinct 13-planes in a fixed set of size at most 13, a contradiction.

For any remaining prime p dividing the automorphism-group order, Cauchy's theorem and point orbits give p dividing one of 133, 132, 130 or 120. Their combined prime divisors are 2, 3, 5, 7, 11, 13, 19. After the exclusions the possibilities are 3, 7, 11 and 19. These necessary restrictions allow both rigid examples and actions of several odd orders.

- [Automorphism groups of the two Steiner triple systems on 13 points](https://iris.unipa.it/retrieve/674a8990-dc17-457f-b6b2-f2261c09ebde/Picture%20STS%2813%29_2023_01_05.pdf)
