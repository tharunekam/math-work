# Residual obstruction to six-point exterior blocks

Suppose a physical plane P has an invariant partition of its 120 exterior points into twenty six-point blocks. The [fifteen-block exclusion](no-eight-point-exterior-block.md) shows that the thirteen center translations act without fixed points on these twenty blocks. The three translations at each physical line of P have two ten-block orbits.

**Theorem.** At every physical point p of P the residual design on its 66 directions must have the following property, with D its block of six directions in P. The 60 directions outside D partition into ten fibers of size six. At each d in D the twelve residual blocks other than D through d partition into two sets of six. Delete d from those twelve blocks. The six five-sets in each class are all transversal to the same five fibers, meeting each of them once, and together cover those fibers. The other class does this for the remaining five fibers.

In fact the twenty exterior blocks pair under the involution at p. Every pair of blocks contains the endpoints of precisely six physical p-rays and hence gives one fiber. For the line of P corresponding to d, either ten-block orbit is a union of five such block pairs. Its sixty physical exterior points are six ten-point pencil parts, each of which projects bijectively onto the ten blocks. The five p-rays in such a part represent the five fibers once each. These rays are exactly the five directions other than d on the corresponding residual block. This proves the assertion simultaneously at all six directions of D.

For any two members of the same exterior block, their joining physical line h is disjoint from P and lies in no plane meeting P along a line. Indeed each physical ten-point part maps injectively, and a physical midpoint in P would fix the exterior block. The thirteen planes through h must meet P once each: each point of P belongs to precisely one of the planes, and none contains two such points. Thus even a plane disjoint from P meets each exterior block at most once. The same deduction holds for a block of size three.

## An integral restriction independent of the catalogue

Represent the six balanced fiber splits by a matrix W of ten rows and six columns with entries plus or minus one. For each of the seventy residual blocks disjoint from D, record its intersection sizes with each of the ten fibers, making a 10 by 70 integer matrix K. Each point of a fiber lies on seven residual blocks avoiding D. Its six other blocks contain, respectively, the six points of D. The 15 pairs within a fiber occur only on the seventy disjoint blocks. Hence the diagonal of the Gram matrix of K equals 6·7 + 2·15 = 72.

For distinct fibers i and j, each coordinate where their signs agree covers exactly six of their 36 cross-pairs, through its six transversal five-sets. No cross-pair repeats. The other pairs belong to the D-disjoint blocks, giving off-diagonal entry six times the Hamming distance of the two sign rows. Equivalently, with J the all-one matrix,

    K Kᵀ = 72 I + 18 J − 3 W Wᵀ.

Since every column of W is balanced, the largest eigenvalue of WᵀW is at most 24. In particular no three fibers have the same signature across all six directions. If three rows were equal, evaluate W on this common sign vector. Three coordinates of the image would be six, and its remaining seven sum to −18 by balance. The squared norm would be at least 108 + 324/7 > 6·24, contrary to the eigenvalue bound.

## Complete test on six explicit direction designs

The blocks are the three Zagreb examples, the [Banakh–Hetman–Ravsky example](https://arxiv.org/html/2507.16009v5#S3.Ex1), and the W247 A4 and Klein-four examples. The [direction reconstruction source](../direction-design-reconstruction/reconstruct.mjs) gives their literal inputs and relabelings, with the two W247 block lists in [new-direction-designs](../new-direction-designs/). Their earlier full-geometry section exclusions are independent.

For each anchor D and each d in D, enumerate the 462 unordered splits of the twelve five-sets into two halves of six. Use the representative containing its first five-set. The intersections of six chosen binary half-cuts on the sixty external directions must all have cardinalities divisible by six, because each resulting part is a union of fibers. The program tests that necessary condition without prescribing the fibers or accepting any approximate divisibility.

| Design | Anchors up to the input symmetries | All anchors | Cut tuples passing four axes | Cut tuples passing five |
|---|---:|---:|---:|---:|
| Zagreb 1 | 11 | 143 | 0 | 0 |
| Zagreb 2 | 11 | 143 | 0 | 0 |
| Zagreb 3 | 11 | 143 | 0 | 0 |
| Banakh–Hetman–Ravsky | 11 | 143 | 0 | 0 |
| W247 A4 | 17 | 143 | 1 | 0 |
| W247 Klein four | 47 | 143 | 2 | 0 |

The cut tuple counts use the 108 tested representatives in their input axis order. The absence of a six-axis solution is invariant under reordering and holds for all 858 anchors. The checker intersects existing cells with a new half and its complement. It keeps each tuple exactly while every new cell has size a multiple of six. Pairwise intersection divisibility is an earlier necessary filter. A synthetic ten-fiber instance passes all six original steps in the same checker. These six catalogue inputs cannot realize the required pencil arrangement. Unknown residual designs remain possible.

From this directory, reproduce the census with

```sh
node six-model-anchors.mjs ../direction-design-reconstruction > /tmp/w247-six-anchor-input.txt
c++ -std=c++20 -O3 -o /tmp/w247-six-fiber-halves six-fiber-halves.cpp
/tmp/w247-six-fiber-halves < /tmp/w247-six-anchor-input.txt > /tmp/w247-six-fiber-replay.tsv
cmp /tmp/w247-six-fiber-replay.tsv six-fiber-halves.tsv
```

Each TSV row gives the model, anchor index, verified orbit size, and seven prefix counts for zero through six axes.
