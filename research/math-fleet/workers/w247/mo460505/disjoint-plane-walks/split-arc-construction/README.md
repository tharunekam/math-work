# A 134-block packing with a Steiner 13-section on 66 points

The [literal 134-block table](c13-arc-classes-46-1.packing.json) gives six-element subsets of 66 points. Its 2,010 point pairs are all distinct. The 135 uncovered pairs are entirely among 39 exterior points. The marked first thirteen points form a Steiner triple section, and the first 27 form a maximal 3-arc of the packing. The [short independent check](check-literal.py) inspects the labels and pairs directly.

This construction realizes the difficult mixed incidence stage of the [split-arc conditions](../split-arcs.md). Fix a Steiner triple system on a set S of thirteen points and a set H of fourteen more. For each s in S choose one perfect matching of H. Require the thirteen matchings to partition all edges of the complete graph on H. The 26 triples on S together with the 91 triples consisting of a color and a matched edge form a Steiner triple system on the 27-point arc.

An exterior point uses a parallel class of nine arc triples. There must be 39 such classes. Each arc triple must occur on three classes, and two classes may share at most one triple. These conditions make a six-block for every arc triple, containing the triple itself and its three incident exterior points. The resulting 117 blocks realize all pairs on the arc and every arc-to-exterior pair. The remaining graph on the 39 classes has degree twenty and 390 edges. Two vertices are adjacent exactly when their classes are disjoint. A full direction design requires an edge partition of this graph into 26 six-cliques.

## All cyclic families of the 117 mixed blocks

Prescribe a regular cyclic action of order thirteen on S and on thirteen of the fourteen points in H, with the remaining point called infinity. In coordinates modulo thirteen its generator adds one in both regular orbits. Give the neighbor of infinity in the matching of color zero coordinate zero. The six other pairs of this starter partition the twelve nonzero residues. Their unoriented differences use each distance from one through six once. Conversely these conditions suffice: the translates of the starter partition the edges of H.

Direct enumeration gives 133 labelled starters. There are four labelled cyclic Steiner triple systems on S, all related by multiplication by a nonzero residue. Fix the least of these systems. Its stabilizer among the multipliers is {1,3,9}, leaving 53 relative starters. This accounts for independently chosen coordinate origins and a common choice of generator. [Enumeration](01-starters.py) · [53 input representatives](c13-starter-inventory.json)

Each parallel class uses exactly two triples on S and seven triples meeting H. Enumerate the pairs of disjoint S-triples. Their seven remaining colors must be carried by a rainbow perfect matching on H. For each relative starter this enumerates every possible parallel class. A cyclic family of 39 classes consists of three orbits of thirteen. The search rejects an orbit if two of its classes share two triples or a triple occurs more than three times. For each triple of surviving orbits it checks all class-pair intersections and the occurrence count of every one of the 117 triples. Three choices survive across the 53 starters. [Search](02-classes.py) · [Complete 53-case receipt](c13-all-starters-search.log)

| Relative starter and class choice | Exterior six-cliques | Maximum pairwise edge-disjoint six-cliques | Total blocks |
| --- | ---: | ---: | ---: |
| [1, first choice](c13-arc-classes-1-1.json) | 13 | 13 | 130 |
| [46, first choice](c13-arc-classes-46-1.json) | 130 | 17 | **134** |
| [46, second choice](c13-arc-classes-46-2.json) | 0 | 0 | 117 |

The maximum in each row allows arbitrary exterior six-blocks. In the middle case every edge belongs to a six-clique, but the graph has no decomposition. An unrestricted edge-partition search terminates in four nodes. A separate maximum-clique search on the graph of pairwise edge-disjoint six-cliques finds the maximum of seventeen and supplies seventeen literal exterior blocks. Its greedy coloring bounds and 25,464 recursive nodes certify optimality for these 117 fixed mixed blocks. [Completion search](03-complete.py) · [Maximum packing](04-pack.py) · [Packing receipts](c13-max-packings.log)

The calculations exclude a full design with this cyclic mixed incidence pattern even when the 26 exterior blocks may break the symmetry. They leave unrestricted split-arc constructions open.

## Replay

Run the four programs in this directory. The first two regenerate the starter inventory and three literal class systems.

```sh
python3 01-starters.py
python3 02-classes.py
python3 03-complete.py c13-arc-classes-1-1.json c13-arc-classes-46-1.json c13-arc-classes-46-2.json
python3 04-pack.py c13-arc-classes-1-1.json c13-arc-classes-46-1.json c13-arc-classes-46-2.json
python3 check-literal.py
```
