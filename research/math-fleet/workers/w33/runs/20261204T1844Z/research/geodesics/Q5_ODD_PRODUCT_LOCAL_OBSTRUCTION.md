# The positive-direction product fails even star cardinality optimality

Take the checked Q5 graph with `D=-2`, `Q_0=2`, 54 edges, and energy
376. Delete direction zero to obtain two horizontal Q4 facets H0,H1,
and let `tau(x)=+1` on the 11 retained direction-zero sites, `-1` on
the other five. A site x in Q4 corresponds to the two Q5 vertices
`2x` and `2x+1`.

On `Q4 x Q_m`, with vertices `(x,y)`, retain horizontal edges according
to `H_(parity y)`. Let the outer core be an odd-face signed Q_m graph
whose signed degree at every vertex is the positive constant
`lambda=sqrt(m)`. In outer direction a, the product's edge sign is
`tau(x) sigma_a(y)`. A positive sign means retained. The preceding
construction and its general counting argument are separate from the
local optimality question tested here.

## 1. An edge-increasing star valid for every m in this family

At base site `x=0`, `tau(0)=-1`. In H0 the current horizontal directions
are 2 and 3. The base site edge `0--1` is absent in **both** H0 and H1;
it is the unique such edge. At `(0,y)` with y even, make this change:

1. Remove the two current horizontal edges and select only direction 0,
   leading to base site 1.
2. Replace the retained outer directions by all the currently missing
   outer directions.

The changed star remains square-free. No horizontal face can be full
because there is only one selected horizontal direction. In any outer
face whose two root directions were missing, the other two edges could
not both have been retained: the old core or its complement has an odd
number of retained edges on every face. Thus selecting the missing
outer directions is a legal outer star. Finally, every mixed face using
the selected horizontal edge has its opposite horizontal edge absent,
because `0--1` belongs to neither horizontal facet.

The old outer count is `(m-lambda)/2`; the new outer count is
`(m+lambda)/2`. The exact net edge gain is therefore

\[
\boxed{\quad \lambda-1=\sqrt m-1.\quad}
\]

In particular the positive-total-defect m=16 instance fails the
single-star **cardinality** requirement, without constructing a Q20
edge list. Its positive defect remains a statement about a graph outside
the required joint normal form.

More generally, in any such product over a k-dimensional base, a
negative site x can discard all horizontal incident edges and replace
its outer star by all missing outer directions. At outer parity p, the
gain is `lambda-d_(H_p)(x)`. Thus star cardinality optimality requires
`d_(H_p)(x)>=lambda` for every negative site and both parities. In
particular `lambda<=k` when any negative site exists. One may add a
set of horizontal edges absent in both base layers if those choices
form a legal horizontal star; mixed faces involving them remain safe.

## 2. Exact Q8 specialization, m=4

Use the explicit 3-regular core G4 in which every face contains three
edges. The product on 256 vertices has 648 edges, energy 6768, and
`D=-8`, in agreement with the general formula. Its full face census is:

| Face type | Empty | One | Adjacent two | Opposite two | Three |
| --- | ---: | ---: | ---: | ---: | ---: |
| Horizontal/horizontal | 0 | 8 | 80 | 24 | 272 |
| Mixed | 24 | 168 | 64 | 8 | 760 |
| Outer/outer | 0 | 120 | 0 | 0 | 264 |

All eight complete directions are maximum-cardinality. Their retained
counts (and exact maxima) are `(80,88,72,104,76,76,76,76)`. The first
horizontal direction nevertheless has a cardinality-preserving energy
improvement to 6752, changing D to -16. The other seven directions
already have minimum energy at their maximum count. The general
parity-layer exchange for the first direction is covered by the separate
product analysis: in every odd outer layer replace horizontal edge
`2--3` by `0--1`.

The direct star check covered all 65,536 center/choice pairs. There
were 14,504 legal choices, and 72 distinct centers admit a strict
lexicographic improvement. With encoded vertex `v=x+16y`, an especially
simple improving star occurs at `v=0`. Its old directions are `{2,3,7}`;
the replacement `{0,4,5,6,7}` produces 650 edges, energy 6798, and D=-9.
This particular Q8 change uses all four outer directions; the uniform
all-m proof above only needs the complementary outer directions.

`check_q5_g4_product.py` reconstructs the graph from the immutable Q5
edge list and an explicit core formula, checks every face and every
vertex-pair common-neighbor count, solves each full direction exactly,
independently replays its feasible-flow certificate, and checks every
star choice. The full input and certificates are retained in
`q5-g4-product-exact-receipt.json`. This is finite verification plus
the ordinary all-m star argument, not a Lean proof or root solution.
