# The stabilizer of five transversal sections

Let $D$ be a Steiner 2-(66,6,1) design and $z$ one point. The thirteen blocks through $z$ divide the other 65 points into thirteen pencil groups of size five. Suppose these points also split into five thirteen-point sections, each meeting every pencil group in a single point and every block in zero, one, or three points. Let $G$ be the stabilizer of $z$ and the unordered collection of the five sections.

**Then $G$ is trivial, cyclic of order three, or cyclic of order five.** Its action on the five sections is faithful. Its pointwise action kernel on the thirteen pencil groups is trivial unless $G$ is itself cyclic of order five. Consequently a distinguished cyclic group of order five acting commonly across the pencil groups is the entire partition stabilizer, as well as the full subgroup of its normalizer preserving these five sections.

This is an automorphism restriction on a residual design with the stipulated partition. None of the arguments requires an action of order five to exist.

## Two coordinate actions

Each point other than $z$ has a unique pencil group and a unique section. An element of $G$ acts by a permutation $p$ on the thirteen groups and a permutation $s$ on the five sections. The pair $(p,s)$ acts faithfully. As shown in the [section counting argument](README.md), every block away from $z$ meets a unique section in three points and three other sections once. Its three points in the first section form its heavy triple; the other three points form its light part. This counting applies without a cyclic action. Within each section the heavy triples form a Steiner triple system on thirteen points.

If $s$ fixes a section, $p$ preserves the corresponding triple system. For a nonidentity automorphism of a triple system on thirteen points, its fixed set is closed under taking the third point. Its size $f$ is at most six. In fact, the lines joining a moved point to the $f$ fixed points have distinct third points outside the fixed set, which gives $f\le 12-f$. For $f\ge2$ the fixed set is itself a triple system. In particular the only possible positive values at most six are 1 and 3.

## The action cannot contain an involution

An involution always fixes some section. If $p$ is a nonidentity involution, its fixed set in that section has one or three points. For three, the three fixed points themselves are an invariant heavy triple. For one, the heavy triple containing a moved point and its image has the unique fixed point as its third member. In both cases there is an invariant heavy triple containing every fixed group index. Its unique ambient six-point block is also invariant. Its three light group indices would form an invariant three-set disjoint from all fixed indices. This is impossible for an involution.

It remains to consider an involution with $p$ the identity. Its action on sections either fixes one section or fixes three. In the first case, any heavy triple in the fixed section consists of fixed points. Its unique ambient block would have a complementary three-set of moved points, again impossible. In the second case at least 40 physical points are fixed. In a Steiner 2-(66,6,1) design a nonidentity automorphism fixes at most sixteen points. Through a moved point at most one invariant block can occur, as such a block must contain its image. That block contains at most four fixed points, and each of the other twelve blocks contains at most one. If there is no invariant block through the moved point the bound is thirteen. This excludes the second case.

## Faithfulness on the sections

Consider a prime-order element fixing the five sections individually. If $p$ were the identity, the element itself would be the identity. Its order is therefore a prime at most thirteen. Order two has been excluded.

For order three, $f\equiv1\pmod3$, hence $f=1$. Among the 26 heavy triples of any one section at least two must be invariant, by orbit counting. For one such triple its ambient block is fixed. The three light points belong to three distinct sections, fixed individually, so those three light points must be fixed. They belong to three distinct group indices, whereas $p$ has only one fixed index.

For order five, $f\equiv3\pmod5$ and the fixed three indices form a heavy triple. Its invariant ambient block would again require an invariant three-set outside all fixed indices. Orders seven and eleven would give six or two fixed points, respectively, which are impossible fixed triple systems.

Finally, an element of order thirteen fixes $z$ and has five thirteen-point orbits in the remaining points. The five fixed sections would have to be precisely those orbits. Krčadinac classified all three isomorphism types of Steiner 2-(66,6,1) designs admitting an element of order thirteen. Each full automorphism group has order 39, and its Sylow 13-subgroup is unique. In his numbering one of its five point orbits is always $\{2,3,\ldots,14\}$. The following literal blocks of the three designs meet this orbit in precisely two points.

| Catalogue record | Six-point block |
| ---: | --- |
| 1 | 2, 4, 31, 32, 37, 48 |
| 2 | 2, 4, 29, 34, 35, 44 |
| 3 | 2, 4, 32, 37, 38, 47 |

This rules out the orbit as a section in every case. The classification and GAP records are available from [Krčadinac's classification table](https://web.math.pmf.unizg.hr/~krcko/results/steiner.html) and [his three explicitly labelled designs](https://web.math.pmf.unizg.hr/~krcko/results/steiner/2-66-6-1.des).

Cauchy's theorem now gives trivial kernel on the five sections. Thus $G$ is an odd-order subgroup of $S_5$. Its order divides 15. A putative order-15 subgroup has normal Sylow subgroups of orders three and five, and would contain an element of order 15. A permutation of five letters cannot have this order. This yields the stated list. An element of order three acting trivially on the thirteen groups would fix the points in its two individually fixed sections, exceeding the sixteen-point bound. Hence any nontrivial kernel on the thirteen groups is the entire group of order five.
