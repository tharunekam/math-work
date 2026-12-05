# Exact completions on three vertex stars in the eight-cube

Let a star consist of all eight edges incident with a cube vertex.
Take any of the 52 labelled square-free 682-edge graphs in
`q8_multi_stars.txt`. Change arbitrary edge indicators in the union of at
most three stars. Every square-free completion has at most 682 edges.
Every completion attaining 682 belongs to the same set of 52 graphs.

Two centers interact only when their Hamming distance is at most two.
Indeed an edge common to two stars joins their centers, and a coordinate
square containing edges in both stars contains the two centers. For
disconnected sets of centers the moving edges and affected-square
constraints therefore split over the connected components. Each
component's original assignment is optimal by the smaller searches.
Equality in their summed bounds forces equality in every component.
The changes can then be made component by component, staying in the set
of 52 at every step.

For connected centers, let $M$ be the set of moving edges. Inspect each
face incident to a center once. Discard the face if it has an absent edge
outside $M$. For every remaining face record the set of its edges in
$M$. A set of absent moving edges gives a square-free completion exactly
when it meets every recorded set. Its allowed size is at most the
original number of absent edges in $M$.

The recursion chooses an unmet set, branching on its first absent edge
in the fixed enumeration. Earlier edges in that set must be present in
later branches, so the completions in different branches are disjoint.
At any node a greedily chosen collection of pairwise disjoint unmet sets
gives a lower bound on further absent edges. At termination a strict
saving in the number of absent edges would yield a 683-edge graph, which
would be checked against all 1,792 faces. Equality records the original
assignment or a changed completion. The checker verifies that the
original occurs exactly once per center set and checks every new
labelled graph directly.

| Centers | Connected choices per seed | Cases | Flexible choices | Changed optimal assignments | Changed assignments outside the 52 |
|---|---:|---:|---:|---:|---:|
| Two | 4,608 | 239,616 | 3,412 | 3,798 | 0 |
| Three | 118,272 | 6,150,144 | 130,592 | 148,490 | 0 |

An independent enumeration on two stars uses their actual eight-bit
incident direction masks. Adjacent centers share an edge. When it is
present, a common retained transverse direction is forbidden if its far
parallel side is fixed present. Centers at distance two share one
coordinate square. They cannot each retain both directions of that
square. On faces containing just one center, two retained perpendicular
edges are forbidden if both opposite sides are fixed present. This
produces 918 changed neutral assignments for adjacent centers and 2,880
for centers at distance two. It also tests all individual stars.

Run the following commands in the directory containing the two sources
and the 52 labelled masks.

```sh
g++ -std=c++20 -O3 q8_star_clusters.cpp -o q8_star_clusters.bin
./q8_star_clusters.bin q8_multi_stars.txt 2
./q8_star_clusters.bin q8_multi_stars.txt 3
python3 -B q8_star_pairs.py q8_multi_stars.txt
```
