# Empty squares in a 304-edge seven-cube

Every square-free \(Q_7\) graph with 304 edges has at most **24 empty
coordinate squares**. If it has at least 23, its seven directional edge
counts must be \(42,42,44,44,44,44,44\) up to permutation. These are
upper bounds. The 180 supplied 304-edge graphs in *q7_orbit_masks.json*
meet every square.

The proof uses counts on parallel faces, including the complete dense
five- and six-cube catalogues. The script *q7_empty_profile.py* checks
each bound using integer arithmetic. SciPy supplies candidate covers
for the finite inequalities. Each candidate is converted into a
verified integer cover, so optimality of the numerical solve is
unnecessary.

## Counting parallel slices

Let \(H\subseteq Q_d\) be square-free. Write \(r_i\) for the number
of its edges in direction \(i\), \(e=\sum_i r_i\), and \(m_{ij}\)
for the number of empty squares with axes \(i,j\). For any set \(S\)
of \(k\ge2\) axes, the \(2^{d-k}\) parallel \(k\)-cubes in those
directions collectively have
\[
       \sum_{i\in S}r_i\quad\text{edges},\qquad
       \sum_{\{i,j\}\subseteq S}m_{ij}\quad\text{empty squares}.
\]
If \(u_k(t)\) bounds the number of empty squares at edge count \(t\),
an upper bound \(b_S\) is obtained by maximizing the sum of
\(2^{d-k}\) values of \(u_k\) at nonnegative edge counts with the
prescribed total. An impossible total eliminates the direction
profile. This elementary maximization uses integer convolution.

When \(k=d-1\), the two facets also have *directional* edge counts
summing coordinatewise to \((r_i)_{i\in S}\). If a table lists upper
bounds for sorted profiles at one or both facet sizes, retain every
permutation of the first profile whose complementary vector is
admissible. Take the maximum of the sum of the two bounds. In the
131-edge six-cube table, only positive-empty cases are supplied.
The program separately admits every zero-empty profile, with the
whole scalar bound of its opposite facet. Thus omitting zero entries
from the stored table does not eliminate a possible completion.

## Certifying an upper bound

For each sorted candidate vector \(\mathbf r\), the linear
inequalities are
\[
 \sum_{\{i,j\}\subseteq S}m_{ij}\le b_S,\qquad 2\le |S|<d .
\]
Use an integer scale \(M=100000\). For any nonnegative integer
coefficients \(y_S\) with
\(\sum_{S\supseteq\{i,j\}} y_S\ge M\) on every direction pair,
\[
 \sum_{i<j}m_{ij}\le
 \left\lfloor\frac{\sum_S y_S b_S}{M}\right\rfloor .
\]
The verifier checks every coefficient and every coverage inequality.
If rounding leaves a pair undercovered, adding weight to the
two-element set of that pair restores coverage. Direction counts
lie between \(\max(0,e-2\operatorname{ex}(Q_{d-1},C_4))\) and
\(2^{d-1}\). Enumerating all nondecreasing integer vectors within
this range and of sum \(e\) covers every graph.

## Initial bounds and dense inputs

For \(d=2,3\) the script enumerates the face capacities directly.
It initializes the higher-dimensional scalar bounds by splitting
along each possible axis into opposite facets. If \(r\) edges cross
a split, its two facet sizes have sum \(e-r\). Maximize their
combined empty-square count over all splits and profiles subject
to \(\sum_i r_i=e\), then divide by \(d-2\), the number of
codimension-one facets containing each square. A second bound
follows from the fact that a nonempty face carries at most three
edges. For \(Q_4\), each of the three pairings of its four axes
partitions all its edges into eight squares. Each pairing has at
most \(\lfloor(24-e)/3\rfloor\) empty squares, and every square
appears in exactly one pairing.

At \(54,55,56\) edges, direct examination of every five-cube orbit
gives \(u_5=4,1,0\) respectively. At 131 edges the six-cube
enumeration gives at most two empty squares, and at 132 every
square is met. The 132-edge file supplies all allowable profiles.
The list of marked 131-edge examples with an empty square supplies
all positive values in the sparse profile table above.
See *q5_dense_orbits.md*, *q6_dense_proof.md*, and the 131-edge
enumeration associated with *q6_edit_results.txt*.

The integer cover calculation further gives the following upper bounds.

| Dimension | Edge counts | Maximum allowed empty squares in that order |
| ---: | --- | --- |
| 5 | 53, 52, 51 | 6, 8, 10 |
| 6 | 130, 129, 128, 127 | 10, 13, 16, 19 |
| 7 | 304 | 24 |

There are 243 seven-dimensional profiles left after these finite
tests. The largest bound is 24 on the single profile in the
statement. The bound on every other profile is at most 22.
For the exceptional profile, write 0 and 1 for its two 42-edge
directions. At most four empty squares use both, since the 32 squares
in that orientation have 84 retained sides and each nonempty square
has at most three. At most ten empties avoid axis 0, and at most ten
avoid axis 1, by the two-facet profile bounds checked in the replay.
Those three subsets together cover all empty squares. With at least
23 empties, at least nine omit each light axis. Neither light axis
can split into two 131-edge facets, since each such facet has at
most two empties. The total horizontal edge count is 262, so both
light directions split into one 130-edge and one 132-edge facet.
If there are 24 empties, the three counts must equal (4,10,10)
and no empty square can avoid both light axes. The 28 nonempty
squares parallel to the light pair then have exactly three retained
sides each.

Run *q7_empty_profile.py* from the research directory containing
the named catalogues and compare its output with
*q7_empty_profile.txt*.
