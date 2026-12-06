# Exact probability certificates for finite palette exceptions

Fix a finite set A of a anchors, a disjoint set B of b anchors, and a countably infinite tail. A–B edges have private colors. Edges inside B choose independent uniform colors from a fresh set of size r. Inside A one may use the tail baseline, a shared color, a private color on each edge, or the color of its smaller endpoint in a fixed total order. The two anchor-to-tail roles independently use the baseline, a shared color, or one private color per anchor. All positive roles use disjoint palettes. The infinite tail itself has a single baseline color.

Write x,y for the selected numbers of A,B anchors. The deterministic part of the palette has size D(x,y)=1+I(x)+U(x)+V(y)+xy. Here I is respectively zero, the indicator of x≥2, T(x), or max(0,x−1). The attachment functions are zero, the indicator of positive size, or that size. The remaining z colors appear on the selected B edges. A forbidden palette of size m requires z=m−D(x,y).

For y≤1 check z=0 directly. For y≥2 only 1≤z≤min(r,T(y)) can occur. The certificate skips inputs where z=r is possible. For each 1≤z<r let y_z be the smallest remaining dangerous y. Any offending set at a larger y contains a y_z-subset whose internal edges use at most z colors. For one prescribed set of y_z vertices and z colors the probability is (z/r)^T(y_z). A union bound over vertex and color subsets gives the term C(b,y_z)C(r,z)(z/r)^T(y_z). Add r((r−1)/r)^T(b) for the possibility that any of the r intended colors fails to occur in the full B. A sum less than one proves the existence of a full coloring of size D(a,b)+r that avoids m. The executable compares exact integers using common denominator r^T(b).

Run `node random-palette.mjs` to reproduce the regression for (m,c)=(656,12941). All bounds are deterministic integer calculations. The regression is an independent existence argument for a previously completed finite case. The accompanying method needs no assertion of research priority and does not give an explicit assignment to each B edge.

## Published antecedent

Ranđelović's Section 2 and Lemma 7 use a rainbow complete bipartite graph and independent random colors inside one vertex class to force color coverage on large subsets. The current certificate tests individual forbidden palette sizes with exact binomial probabilities for specified finite parameters. [Ranđelović, Section 2](https://arxiv.org/html/2512.04233v1#S2)
