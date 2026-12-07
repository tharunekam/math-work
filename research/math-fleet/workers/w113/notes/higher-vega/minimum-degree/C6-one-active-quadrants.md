# An asymmetric sparse half near a single active diagonal

Keep the unaltered weighted nine classes of C6-boundary-half.md. Write
T=t_0, J=t_1+t_2 and s=T+J. Suppose A_0–B_0 is the unique active
outer diagonal, T≤1/6, s≤1/4 and J≤1/72. Then the original graph
has a half of unordered energy at most

    1/72+5J/12+13J²/8 ≤ 829/41472 < 1/50.

These hypotheses do not limit the ratio t_1/t_2 or require a positive
lower bound on the smaller inactive class. The proof uses the degree
constraints at real physical vertices.

If X_1–X_2 is empty, take A_0,X_1,X_2 as an independent set of mass
2/3−s and fill the remaining δ=s−1/6, if positive, from B_0. The latter
has no edges to the selected X classes, so the cost is at most δT≤1/72.
This fits: an active diagonal requires T≥h=1/3−s≥1/12≥δ. In particular
the opposite-empty conclusion holds here without any upper bound on J.

Assume X_1–X_2 has an edge. Let D=1/3−2T≥0. The selected diagonal implies
T≥h, hence T−h=J−D≥0. Every nonisolated A_0 or B_0 vertex has diagonal
degree at least h and misses mass at most J−D in its opposite class.
Consequently each X_0 vertex has neighbor mass ≤J−D in at least one of
A_0,B_0. Indeed, if it sees a nonisolated A_0 vertex, its B_0 neighbors
must be nonneighbors of that vertex. Otherwise its A_0 neighbors are all
isolated, and all isolated A_0 have total mass at most J−D since there
is a nonisolated B_0 vertex.

There is a second bound on X_1–X_2. For u∈X_1, put d_u equal to its
missing mass in X_2. Its degree into X_0 is at least T−t_1+d_u, since
its remaining possible neighbors lie in A_1,B_1 and X_2. For v∈X_2
the corresponding lower bound is T−t_2+d_v. On an actual edge uv these
two neighborhoods are disjoint. They must fit inside X_0 of mass
x_0=1/3−J, proving d_u+d_v≤D. Every nonisolated vertex of the pair
therefore misses at most D in the opposite class. Repeating the preceding
argument shows each X_0 vertex has neighbor mass ≤D in at least one of
X_1,X_2.

## Selecting the half in the original graph

Assign each X_0 vertex its weak choice of A_0 or B_0 and separately its
weak choice of X_1 or X_2, breaking ties arbitrarily. There are four
quadrants. Take the two groups assigned by a largest quadrant in full;
they have no edges between them. If the selected X group is X_j and k is
the unused inactive index, the remaining quota from X_0 is R=1/6+t_k.
It fits in X_0. Its mass H=x_0/2 satisfies R=H+e with
e=J/2+t_k≤3J/2, and e≤H/2 since J≤1/72.

Fill X_0 in order: first from that largest quadrant (mass f), then from
the two adjacent quadrants, and finally from the opposite quadrant (mass g)
if necessary. Each chosen unit costs at most J from its two weak classes,
plus at most L for each of its two strong classes that was chosen,
where L=max(T,x_1,x_2). Units in the largest, adjacent and opposite
quadrants have, respectively, zero, one and two such strong classes.
The resulting cost is at most

    R J + L [(R−f)_+ +(R−2H+g)_+].

Here f≥H/2 and g≤min(f,2H−f). For H/2≤f≤H the bracket is at most
max(H/2+e,2e), by using g≤f and separating the two signs. For f≥H
use g≤2H−f to obtain a bound of 2e. Since e≤H/2, the bracket is
at most H/2+e=x_0/4+J/2+t_k≤1/12+5J/4.

Finally R≤1/6+J and L≤1/6+D/2≤1/6+J/2, since x_1,x_2≤1/3−T.
Inserting these bounds gives the claimed polynomial. At J=1/72 it is
829/41472, with strict gap 11/1036800 from 1/50.

## The boundary template

At J=0 and T≤1/6 with a weakly active diagonal, the degree inequalities
force T=h=1/6. In the positive-diagonal, positive-X_1–X_2 limiting model
both pairs are complete. The X_0 part splits according to its vertical
side and its X_1/X_2 side. Every such vertex must see a full side of each
pair by the degree floor. Each of the four outer vertices needs one sixth
of X_0 neighbors, so the quadrant masses have form z,1−z,1−z,z in units
of one sixth. The two disjoint outer edges and their four two-neighbor
quadrants form a subgraph of the Wagner graph F_3; in the labeling of
the verifier its map is (0,4,2,6,5,3,7,1). The exact normalized sparse
half value on that full eight-site template is min(z,1−z)/36. A
literal endpoint enumeration proved all 1,216 feasible interval-tagged
quadratics nonnegative after subtracting the target, and produced a
single attaining selector on each half of the parameter domain.

The J=0 graph is a limiting template; in a finite equal-vertex-weight
six-landmark graph the actual landmark classes have positive size.
