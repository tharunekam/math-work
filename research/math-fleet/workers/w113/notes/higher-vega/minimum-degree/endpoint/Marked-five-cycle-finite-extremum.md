# The finite extremum for five-cycle images with a failed six-slot property

Fix \(k\ge1\). Among all triangle-free graphs on \(30k\) vertices which map to a five-cycle, have minimum degree at least \(10k\), and have a sequence of six vertex positions with no vertex adjacent to three positions, the largest possible minimum number of edges in a \(15k\)-vertex set is
\[
             \boxed{\max(18k^2-7k+2,\;18k^2-6k)}.
\]
For \(k=1\) the extremal five colors have equal sizes. Both color profiles occur for \(k=2\). For every \(k\ge3\) the profile in a suitable cyclic order is
\[
                     (6k,6k+1,6k+1,6k,6k-2).
\]
These statements classify the color profiles of extremal graphs and exhibit a largest permitted physical graph for each profile. A proper subgraph can retain the same minimum.

## A marked five-cycle image has only three free color populations

Double-count incidences with the six positions. Every physical vertex sees exactly two, and every landmark has degree \(10k\). The six positions induce a triangle-free two-regular graph and hence a six-cycle. Their distinct neighborhoods on this cycle guarantee distinct physical vertices. Each label seen by a physical vertex is an independent pair of landmark positions. [Six-landmark reduction](Direct-D2-endpoint-reduction.md)

If no opposite pair occurs, every label consists of two even positions or two odd positions. Among the three even positions any two labels intersect, and likewise on the odd positions. Since adjacent physical vertices have disjoint labels, the entire graph is bipartite and has an independent half. Otherwise an opposite pair has a common neighbor. Color the marked cycle in the target \(C_5\). Its six steps are \(\pm1\); their sum must be zero since it is even, divisible by five and of absolute value at most six. On a three-edge arc to an opposite position, sharing a neighbor requires the endpoint colors to coincide or differ by two modulo five. Of the possible sums \(-3,-1,1,3\), only the two with absolute value three qualify. Thus the three successive steps have the same sign and the remaining three the opposite sign. Up to relabeling the six landmark colors read \(0,1,2,3,2,1\).

Write \(c_i\) for the color sizes. Colors \(0,3,4\) have forced labels \(\{1,5\},\{2,4\},\{0,3\}\), respectively. Let \(q=(10k-c_4)/2\). The six exact landmark degrees force the following counts.

| Color | Label counts, including the landmarks |
|---|---|
| 1 | \(\{0,2\}:q,\quad\{0,4\}:q,\quad\{2,4\}:c_1-2q\) |
| 2 | \(\{1,3\}:q,\quad\{3,5\}:q,\quad\{1,5\}:c_2-2q\) |

Indeed the degree of landmark 0 involves \(c_4\) plus the first two color-1 groups. Landmarks 2 and 4 have the same degree, each involving \(c_3\) and the common third color-1 group, so the first two groups have equal size. The other color follows by reflection. Summing gives
\[
                  c_1+c_3=c_0+c_2=(30k-c_4)/2 .
\]
In particular \(c_4\) is even. With \(c_i=6k+d_i\), the deviations \(d_0,d_3,d_4\) determine \(d_1=-d_3-d_4/2,\ d_2=-d_0-d_4/2\).

Keep the six exact landmark rows and fill every permissible edge between ordinary vertices whose colors are consecutive. This preserves triangle-freeness, the witness and the degree lower bound, and can only raise the minimum half cost. The resulting graph is determined completely by its fifteen independent cells, the six individual landmarks and the nine ordinary color-and-label classes. Thus no assumption of completeness between the ordinary vertices of the original graph is required.

## Two physical constructions attain the bound

For \(d=(0,0,0,0,0)\), the exact optimum is \(18k^2-7k+2\). The complete graph construction, a realizing half and the original independent endpoint certificate are recorded separately. [Balanced physical construction](Tight-cycle-near-five-extremizers.md)

For \(d=(0,1,1,0,-2)\), take all of colors 0 and 2 and \(3k-1\) vertices from color 4. Its only internal edges join color 0 to the chosen part of color 4, costing \(6k(3k-1)\). In the fifteen-cell maximal construction every vertex has degree at least \(10k\) and the six landmark degrees are exactly \(10k\). The independent lower check enumerates full cells and one pivot outside them. A two-cell transfer at constant mass has a concave quadratic objective, so some minimum is of this form. For each policy its feasibility is an integer interval of \(k\) and its original edge cost a quadratic in \(k\). Its excess above \(18k^2-6k\) is checked at interval endpoints and the nearest feasible integers to its stationary point, including the asymptotic sign on unbounded intervals. This proves equality for all \(k\), with an integral attaining half.

## Uniform truncation of all competing color profiles

Suppose a graph can at least match \(18k^2-6k\). With \(w_i=c_i/(30k)\), \(\beta=e_{\min}/(30k)^2\), its five-cycle relative deficit \(1-50\beta\) is at most \(1/(3k)\). For even order its minimum fractional half equals its minimum integer half by two-vertex concavity. The original-edge stability inequality for the five-cycle gives
\[
 \|d\|_2\le 30k\,\frac{2\sqrt{4/5}}{2-2\cos(\pi/5)}\frac1{3k}<48 .
\]
The strict inequality follows from \(2-2\cos(\pi/5)=(3-\sqrt5)/2>3/8\) and \(\sqrt{4/5}<9/10\). Thus every integer \(d_i\) is between \(-47\) and \(47\), independently of \(k\). [Linear stability for arbitrary original edge sets](Odd-cycle-original-edge-density.md)

For an exposed edge \(e=(i,i+1)\), let \(m=i+3\) modulo five. Fill one endpoint color \(f\) and the isolated color \(m\), then fill \(r=15k-c_f-c_m\) vertices of the other endpoint color. If \(r\le0\) or \(r\) exceeds the pivot capacity, one of the two complementary independent pairs already contains a half. Otherwise this physical template costs at most
\[
    c_f r=18k^2-(3d_f+6d_m)k-d_f(d_f+d_m).
\]
Whenever this is strictly below \(18k^2-6k\) from some \(k\) onwards, the profile is eliminated on that entire tail.

The remaining comparisons use the actual missing edges of the template. For edge 0–1 the missing edges form a star from landmark 0 to the \(c_1-2q\) vertices labeled \(\{2,4\}\); edge 2–3 is its reflection. When the center lies in the full color, choose as many of those leaves in the pivot as possible. When the center lies in the pivot, include it. Edges 3–4 and 4–0 are complete. For edge 1–2 the pivot color has two landmarks each missing \(q\) neighbors of the full color, \(2q-2\) ordinary vertices each missing one, and the other ordinary vertices missing zero. Thus the number of avoided edge pairs is exactly
\[
                 q\min(2,r)+\min\{(r-2)_+,\,2q-2\}.
\]
All distances here refer to the original fifteen physical cells.

There are 327,943 profiles satisfying the bounded coordinates, parity and sum restrictions. The plain quadratic bound eliminates all but eleven on their infinite tails. For each of the eleven, when \(k\ge 6\max_i|d_i|+4\), the star loss equals its whole number of leaves in either orientation, and on the central edge \(2\le r\le2q\). Every exact template then has a single affine deficit from \(18k^2\). One such affine inequality per remaining profile suffices for its infinite tail. The verifier records their coefficients and checks the finitely many earlier feasible orders separately. On the tails every shape apart from \((0,1,1,0,-2)\) lies strictly below \(18k^2-6k\). On the finite orders the only ties are those stated in the theorem. [All-order checker](verify_marked_c5_extremum.py) · [Exact finite and infinite-tail receipt](marked-c5-extremum.json)
