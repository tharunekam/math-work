# Template moves from 180 square-free 304-edge seven-cubes

Take the 180 representatives in `q7_orbit_masks.json` as starting graphs.
A single move freezes all edges outside one template and replaces those
inside it, keeping 304 edges and avoiding full coordinate squares.
The five template families are the square-face boundary patterns classified
in `face_templates.md`. The table counts each starting representative and
each distinct labelled template once. A flexible pair admits a second
304-edge configuration. Changed configurations count distinct assignments
within each such pair. The last column counts cube-isomorphism classes
absent from the starting list.

| Template | Templates per graph | Searches | Flexible pairs | Changed configurations | New classes |
| --- | ---: | ---: | ---: | ---: | ---: |
| Direction | 7 | 1,260 | 0 | 0 | 0 |
| Two-axis corner | 84 | 15,120 | 0 | 0 | 0 |
| Three-axis selector, 0x2e | 420 | 75,600 | 0 | 0 | 0 |
| Three-axis majority, 0x8e | 140 | 25,200 | 298 | 658 | 207 |
| Four-axis, 0x1bd8 | 420 | 75,600 | 15 | 21 | 17 |

The two sets of additional classes are disjoint. Thus the original list
and these single moves yield exactly **404 classes**. All resulting graphs
meet every coordinate square. The directional, corner and selector
families fix every labelled starting graph, even when size-neutral changes
are allowed. Among the majority searches, 118 pairs admit two assignments
and 180 admit four. Among the four-axis searches, 12 pairs admit two
assignments and three admit four. All other pairs admit one assignment.
The minimum number of changed edges needed to reach a new class within a
single family is 44 for majority and 60 for the four-axis template.

The independently enumerated six-edge star changes in
`q7_star_neighbors.py` contribute 159 additional classes. These overlap
the 207 majority classes in 17 and the 17 four-axis classes in two.
Their union with the template results and the starting list contains
**544 classes**. This is a lower bound on the total number of 304-edge
classes. The census ranges over one move from the 180 specified starts.

## Enumerating the replacements

Each template is the set of edges crossing the boundary of the specified
Boolean truth table on its selected coordinates. Coordinate permutations,
translations and choices of essential axes give the labelled templates.
Each affected square contains exactly two moving edges. Join those
moving edges in the conflict graph precisely when both frozen sides
of their square are present. Legal choices are exactly the independent
sets of this graph. Its bipartition can be computed on all affected
squares before the frozen edges are inspected.

Let the conflict graph have $s$ sites and a maximum matching with
$m$ edges. Its maximum independent sets have size $s-m$. At that
size every unmatched site is included, and exactly one endpoint of
every matching edge is included. Mark a matching edge when choosing
its left endpoint. A conflict between the left endpoint of pair $i$
and the right endpoint of pair $j$ gives the implication
“marking $i$ forces $j$ to be marked”. Unmatched endpoints
likewise force assignments on their neighbors. Closing these implications
transitively and branching on the remaining choices enumerates each
optimum once. The original assignment achieves size $s-m$ in every
search. All changed graphs passed a direct check of all 672 squares.

For isomorphism comparison, sort iterative vertex color signatures from
the marked cube, using the colors of all seven neighbors and the
presence bits on the connecting edges. Consider every possible origin
in the chosen rarest color class. The direction labels at an origin
have invariant signatures from the row populations and the colored
two-step neighborhood. Order these signatures and try every permutation
within a tie. The admissible sets of origins and axis orders correspond
under every cube isometry. Taking the minimum of the complete 448-bit
masks over these choices gives the same key for isomorphic graphs.
Equality of the keys also gives a cube isometry by composing the two
chosen relabellings.

## Independent check for empty squares

The C++ checker tests matchings after deleting a prescribed site or
pair of sites. If a retained site $v$ is forbidden, an alternative
optimum avoiding $v$ exists precisely when the remaining graph
has matching number below $m$. A touched square with both frozen
sides absent can become empty precisely when deleting its two moving
sites leaves matching number at most $m-2$. An untouched square
has the same edges as in the covered input. The independent checker
found 298 flexible majority searches and 15 flexible four-axis
searches. It tested 10,228 and 282 respective candidate vacancies
in those searches, and excluded every one. The separate directional
verifier also found a matching of size $64-r$ after each of the
54,720 deletions of a retained site, where $r$ denotes the original
directional count.

## Reproduction

The source JSON writes the first listed edge as its most significant bit.
The scripts explicitly convert that encoding. Canonical keys in the
output use bit zero for the first edge, with directions ordered first
and increasing lower endpoints within each direction.

```bash
python3 -B q7_axis_closure.py q7_orbit_masks.json
python3 -B q7_axis_uniqueness.py q7_orbit_masks.json
for family in corner selector majority four
do
    python3 -B q7_template_closure.py q7_orbit_masks.json "$family" --seeds-only \
        --new-masks "q7_${family}_firsthop_classes.txt.gz" \
        --transitions "q7_${family}_firsthop_transitions.txt.gz"
done
c++ -std=c++20 -O3 -Wall -Wextra -Werror q7_template_matching.cpp -o q7_template_matching
./q7_template_matching q7_orbit_masks.json
python3 -B q7_firsthop_witness.py q7_orbit_masks.json
```

The four family receipts report the solution-count histograms.
The compressed transition tables give the zero-based seed-list index,
target canonical mask and number of changed assignments. The explicit
majority witness has exactly 96 squares with two retained edges, a count
absent from the 180 released classes. Its short verifier uses literal
sets of endpoint pairs.
