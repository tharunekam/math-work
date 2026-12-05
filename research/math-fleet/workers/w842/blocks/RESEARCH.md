# Exact-color graph constructions

This working branch studies Erickson's question. Write P(c,m) for the assertion that
every exact c-edge-coloring of the countably infinite complete graph has an infinite
induced subgraph using exactly m colors. The candidate theorem states that P(c,m)
fails for every c>m and every member m of the explicit 77-element list in XorArithmetic.

A block on 4 vertices of the two-dimensional binary vector space has three distinct
nonzero differences. A block on 6, 7, or 8 vertices in the three-dimensional
binary vector space has all seven differences. Colors of different blocks are
disjoint, and every edge between blocks has a private color. With a,b,e,d blocks
of the four sizes and any number of singleton vertices, the color count is

    k = n(n-1)/2 - 3a - 8b - 14e - 21d.

The block types are closed under induced subgraph color counts. Four selected
vertices inside the binary cube use either three or six differences; five use
seven, the same deficit as a 4-block with an additional singleton. The exact
spectrum of internal palette sizes misses 41 natural numbers, ending at 205.
Taking the background and, optionally, a shared color on edges to an infinite
tail translates the internal gaps by one or two. Their union has 77 elements.

The analytic tail, the finite positive layouts, the converse classification and
the shift count passed pinned Lean 4.33.1. The disjoint-composition arithmetic
also passed Lean parametrically in the join operation. For the 10,306 finite pairs
with c<208 and m<c on the target list, 8,957 admit one of the same two shifts.
A separate finite calculation gives 286 homogeneous witnesses for the remaining
1,349 pairs. Its independent reconstruction, including the one 18-vertex example
outside the broader homogeneous search, is recorded in finite-audit.json.

The actual Mathlib implementations of the finite graphs, the disjoint join and
the attachment to the infinite graph need a complete end-to-end proof check.
This checkpoint records research. An upstream submission must contain the
checked graph theorem and the exact authorized registered statement.

Prior work: @ordinarybob's public Erickson desk gives the finite range through
512 and uniform families covering 35 of these 77 targets, including m=7.
Ranđelović, arXiv:2512.04233, studies the asymptotic question. The counts here
describe this construction; research priority or a solution of the entire
Erickson question does not follow from them.
