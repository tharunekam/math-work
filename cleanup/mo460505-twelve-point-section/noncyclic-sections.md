# Noncyclic sections and a faithful stabilizer at deficit two

Let S be a 13-point Steiner section in a Steiner 2-(66,6,1) design, and suppose exactly twelve points H outside S avoid its trisecants. Continue with the notation and the two fiber types of [the deficit-two calculation](section-deficit-two.md).

## Faithfulness on the thirteen section points

**The stabilizer of S in the physical design embeds into the stabilizer of its special point α in Aut(S).** This holds for both fiber types. The induced permutation fixes α because its seven fiber sizes differ from those at the other twelve points.

To prove injectivity, first fix S and H pointwise. Every exterior point lies on one or two section trisecants. If it lies on just one, it also lies on at least six double secants by the deficit equation. Thus it is the intersection of two distinct blocks each fixed by its two marked points. Every exterior point is fixed. The pointwise stabilizer of S consequently acts faithfully on H.

Suppose that pointwise stabilizer is nontrivial and take an element g of prime order p. In the empty-fiber case, if g fixes any h in H, then for each h′ ≠ h the block containing h,h′ has one section point and exactly two points of H. That block is fixed as the unique block on h and its section point. Hence all h′ are fixed, a contradiction. So g acts freely on twelve points, giving p = 2 or 3. An ordinary partition has two singleton fibers. If p = 3 their two vertices would both be fixed. If p = 2 then the five two-point fibers at each ordinary point are permuted by an involution, so at least one such pair is fixed as a set in each of twelve partitions. Across all partitions these pairs must be different. Only the six orbits of the free involution on H are invariant two-point subsets. This excludes p = 2.

In the triple-fiber case the three vertices of the special fiber form a g-invariant set T. Fixing a vertex outside T would fix all of H by the same unique-pair argument. Hence g acts freely on the other nine vertices and p = 3. At each ordinary section point its two singleton vertices are fixed individually. At least one of the 24 ordinary singleton incidences uses a vertex outside T. Indeed a vertex of T is paired with two neighbors at α and must meet its nine other neighbors exactly once in the remaining twelve partitions. Therefore it is a singleton just three times there. The three vertices of T account for only nine of the 24 incidences. This gives the required contradiction and proves faithfulness.

## Five exterior pencils after a Pasch trade

A Pasch configuration has four triples on six points with each point of degree two. Exchanging them for the four complementary triples on the same twelve pairs preserves the Steiner property. On the fixed thirteen cyclic labels there are four systems invariant under translation by one. Each has thirteen Pasches. Their 52 single trades give 52 distinct labelled systems, each with eight Pasches. The computation enumerates all six-point supports as an independent check of these counts. Any 13-cycle on the points acts freely on six-element supports, so the number eight rules out a cyclic automorphism for every traded system.

For all 52 such labelled sections and all fourteen archived one-factorizations, **every unordered pair of deleted vertices admits the five compatible pencil traces** from the empty-fiber case with four exceptional points on E. All 91 pairs are covered. The simultaneous translation of the factorization carries the set of 52 traded sections to itself. Thus the seven hole-pair representatives, each tested against every traded section, give 5,096 positive certificates for 66,248 labelled table, section, and hole-pair inputs. No symmetry of an individual traded section is assumed.

The stabilizer of each traded section has order six. Point stabilizers have orders one at six points, two at six points, and six at one point. The verifier enumerates the ordered images of one noncollinear triple, extends each image along the Steiner product to the full section, and checks each resulting permutation on every line. It verifies that the starting triple generates all thirteen vertices. In each factorization seven hole pairs give a fixed special color α. Consequently, in **30,576 of the 66,248 labelled inputs**, every full direction design extending that marked data would have trivial marked stabilizer. In a further 30,576 the order is at most two, and in the remaining 5,096 it divides six.

## Checking the constructions

The native search enumerates the ordinary and exceptional traces through E by exact cover on marked vertices. It selects a trace for the ordinary point and four exceptional traces that cover the 24 double secants once, rejecting any shared block outside E. On the 392 cyclic calibration inputs, its counts of single-point choices agree with the earlier Python implementation for each input individually. For the traded sections there are 48–148 ordinary traces and 1,018–1,548 exceptional traces per representative. The compressed witness file uses the same five-mask format as the cyclic calculation. Its SHA-256 after decompression is eb7e2e80bf9467c6a4b9f7796d3eebe4ec4953375ad1185746dd60229f157fba.

With the [archived one-factorizations](https://github.com/tharunekam/math-work/blob/909f417a7e53043f76c8f08f9c14f1544fb448f1/research/math-fleet/workers/w247/mo460505/disjoint-plane-walks/split-arc-construction/prime-factorizations/thirteen.json) supplied as thirteen.json, replay from this directory with

```sh
python3 -I replay_witnesses.py thirteen.json traded-witnesses.json.gz --pasch-trades
```

The full search can also be regenerated with

```sh
c++ -std=c++20 -O2 -Wall -Wextra -Werror traded_pencils.cpp -o traded_pencils
python3 traded_sections.py thirteen.json ./traded_pencils reproduced.json --cyclic-calibration five-pencil-witnesses.json --workers 4
```

The resulting traces cover the local incidences between the five points on E and the 25 marked points. Existence of the full 66-point design with this section, and of a 133-point geometry, remains open.
