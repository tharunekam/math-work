# Two missing directions at a 13-point Steiner section

This continues W247’s [section extension calculation](https://github.com/tharunekam/math-work/blob/909f417a7e53043f76c8f08f9c14f1544fb448f1/research/math-fleet/workers/w247/mo460505/disjoint-plane-walks/split-arc-construction/section-extensions.md) for the residual design of a prospective 133-point geometry in MO 460505.

Let a Steiner 2-(66,6,1) design contain a set S of 13 points with 26 trisecants inducing an STS(13). Each pair of S is already covered by its section triple. Let H be the points outside S lying on none of these trisecants. Suppose |H| = 12 and put U = S ∪ H. Of the 41 points outside U, exactly four lie on one section trisecant and the other 37 lie on two. Call the four points exceptional.

At each s ∈ S, the seven blocks meeting S only in s partition H. There are twelve ordinary partitions with fiber sizes 2,2,2,2,2,1,1. The remaining partition has sizes either 2,2,2,2,2,2,0 or 3,2,2,2,1,1,1. Indeed, all thirteen partitions together contain exactly 66 pairs of H, with at least five per partition. The forty-one outside points impose the following further restrictions.

| Special fiber | Restriction on its physical block |
| --- | --- |
| The empty fiber, on a block E meeting U only at its section point | E contains at least one of the four exceptional points. |
| The three-point fiber, on a block Q meeting U in four points | Q contains at most one of the four exceptional points. |

## Incidence proof

For an outside point y, let t count its section trisecants. They meet S in disjoint triples because two blocks through y cannot share a second point. Thus 13−3t of the blocks through y meet S in exactly one point. Those blocks cover each of the twelve points of H exactly once. In fact all thirteen blocks through a point of H meet S in one point each, since the point is on no section trisecant and must be joined to each section point.

Call a block meeting S and H in one point each a double secant of U. Among the 13−3t blocks, let d count the double secants, e the empty special fiber if present, and q the special three-point fiber if present. The others have two points in H. Subtracting their actual H incidences from twice the number of blocks gives

    d + 2e − q = 14 − 6t.

Here e and q are each either zero or one, and at most one can be positive. Since y lies outside H, t ≥ 1. The left side is at least −1, so t ≤ 2. Counting the exterior incidences on the 26 section trisecants gives 78. Hence there are exactly four points with t = 1 and 37 with t = 2.

In the empty-fiber case there are 24 double secants. If E contains x exceptional points, these four points together have M = 32−2x incidences with the double secants. If a double secant contains k of them, then k ≤ 1 + binom(k,2), also for k = 0. Each pair of exceptional points occurs on at most one double secant and binom(x,2) pairs have already used E. Therefore

    32 − 2x ≤ 24 + 6 − binom(x,2).

This excludes x = 0. For x = 1 or 4 the bound is attained. Every double secant then contains one or two exceptional points, and every exceptional pair outside the pairs already on E meets on a double secant. In particular, when x = 4 the exceptional points cover the 24 double secants exactly once.

In the triple-fiber case there are 27 double secants. If Q contains x exceptional points, their total incidence with the double secants is M = 32+x. The same pair count gives

    32 + x ≤ 27 + 6 − binom(x,2).

This excludes x = 2, the maximum number of outside points on Q. For x = 1 equality holds. Every double secant then meets the four exceptional points, and each of their six pairs lies on a different double secant.

## All abstract two-point completions in the empty-fiber case

Write α for the special section point. The triples of U leave just 24 pairs uncovered, precisely the marked pairs on the double secants. One point, α, is isolated in this graph. Each section point other than α has degree two. At any h ∈ H the thirteen partitions must pair h with the eleven other points of H once each, so h also has degree two. The graph on the other 24 points is bipartite with parts S ∖ {α} and H, hence a disjoint union of even cycles.

If this graph has c cycles, there are exactly 2^(c−1) extensions to an abstract STS(27), up to swapping the two adjoined points and fixing U pointwise. To construct the extension, color the edges of each cycle alternately with the two new points, form the triple on each edge and its color, and add the triple consisting of α and the two new points. This covers every old-old, old-new and new-new pair exactly once. Conversely, no uncovered old-old pair can be completed by a third old point, since the leave graph has no triangle. The missing pairs with α force its triple with both new points. At every other vertex its two edges must receive different new points. Thus the independent choices of orientation of the c alternating colorings give all completions, with simultaneous interchange accounting for the factor of two. These are abstract triple systems. A physical 27-point extension containing S requires fourteen points avoiding its trisecants.

## Verification against the archived fourteen factorizations

The accompanying Python program starts from the [literal one-factorization tables](https://github.com/tharunekam/math-work/blob/909f417a7e53043f76c8f08f9c14f1544fb448f1/research/math-fleet/workers/w247/mo460505/disjoint-plane-walks/split-arc-construction/prime-factorizations/thirteen.json). It verifies the input Git blob and every labelled edge in each of the fourteen tables. For each of 91 ways to delete two vertices, it constructs every alternating completion, checks every factor and edge again, checks the number of distinct labelled completions, and recovers the supplied one among them. It also enumerates the finite incidence equations used above. For the 1,274 table-and-pair inputs the distribution is

| Completions fixing the original points, modulo exchange of the two new points | Table-and-pair inputs |
| ---: | ---: |
| 1 | 559 |
| 2 | 104 |
| 4 | 533 |
| 16 | 65 |
| 32 | 13 |

These counts preserve the individual table and the chosen unordered pair. The calculation does not quotient by the automorphism groups of the tables. The 133-point existence question remains open.

Run from this directory with the archived table supplied as the argument.

```sh
python3 check_completions.py /path/to/prime-factorizations/thirteen.json
```
