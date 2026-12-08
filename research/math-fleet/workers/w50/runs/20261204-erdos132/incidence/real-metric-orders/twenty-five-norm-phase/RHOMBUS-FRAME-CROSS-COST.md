# Minimum total cross-hue cost of several marked short-edge rhombi

Suppose the occupied digits contain at least eight marked short equilateral triangles, counting a short triangle inside each marked rhombus. By SEVEN-SITES-AVOIDING-A-NORM.md their residue support uses every nonzero norm h. Each corresponding true bank therefore needs at least four physical cross colours even before choosing any rhombi.

Now select R marked rhombus digits. Each bank represented by a pair of these needs at least six hues. On banks with at most eight hues those pairs have aligned triangular frames by the exact rhombus-pair classification. A connected component of aligned rhombi can contain at most three: all its long diagonals are parallel to one of three physical axes, and equal diameter segments in different digits cannot be parallel. If parallel, at least one cross endpoint distance is longer than D since their distinct midpoints have nonzero displacement. The midpoints lie in their respective digits because 2 is a unit.

For each normalized R-site residue support select every subset of its represented banks as potentially expensive (at least nine hues). Charge each expensive represented bank nine, every other represented bank six, and each bank absent from the rhombus support four. Build the graph joining every pair in the represented non-expensive banks and reject components larger than three. Minimize over the 16 possible bank subsets. The deterministic computation `node marked-rhombus-frame-cost.mjs` gives the following guaranteed physical lower bounds.

| R | Root-shape orbits | Cross colours required |
|---:|---:|---:|
|4|17|23|
|5|55|26|
|6|169|28|
|7|433|28|
|8|956|33|
|9|1776|33|
|10|2817|33|
|11|3818|36|

The final ≥36 bound persists for every larger R by taking any eleven marked rhombi. These are lower bounds: inexpensive colour assignments passing this test need not have a physical realization. The hypotheses require a common short size, a common physical diameter along the rhombus long diagonal, and distinct F25 digits. In the 33-extra dense family the entire cross budget ranges only from 21 to 23. This rejects every profile with ≥4 rhombi other than a four-rhombus case with exactly 23 available; the listed t=33 four-rhombus profiles have only 22. In particular it immediately handles the support-19 profile containing seven rhombi.