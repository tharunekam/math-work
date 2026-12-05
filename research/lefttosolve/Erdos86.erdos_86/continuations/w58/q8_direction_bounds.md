# Integer certificates for direction-restricted eight-cubes

Take a square-free 682-edge graph in `q8_star_component_masks.txt`. Its masks
use the least-significant bit for the first edge, enumerating directions
first and then increasing lower endpoints. Select a set of directions
and vary their entire rows. The other edges remain fixed.

For each coordinate square, if one frozen edge is absent then the square
places no restriction on the moving edges. Otherwise all its frozen edges
are present. If it has $r$ moving edges, their indicators must sum to at
most $r-1$. The bounds $0\le x_e\le 1$ also hold for every moving edge.

The archived certificate for a particular direction set gives positive
integer weights on selected square inequalities and an integer denominator
$D>0$. Let $c_e$ denote the total coefficient supplied for moving
edge $e$. Add $\max(0,D-c_e)$ copies of $x_e\le 1$ for each edge.
Every moving edge then has coefficient at least $D$. Divide the summed
right-hand side by $D$, round down and add the number of fixed present
edges. The result bounds the total edge count in every square-free
completion. The starting graph realizes 682 itself.

A numerical linear optimization produces candidate weights. The
verification uses integer additions, comparisons and division. The
separate checker constructs all 1,024 edges as vertex pairs, enumerates
all 1,792 squares, verifies the 682-edge inputs, checks the required
frozen sides for each nonzero weight, and checks that each seed and
direction subset occurs exactly once in an archive.

The four-, five- and six-direction archives contain 910, 728 and 364
cases respectively. Every one gives the exact upper bound 682. In
particular, a square-free graph with at least 683 edges must differ from
each of these 13 graphs in at least seven of the eight directional rows.
The solver and both replay methods are invoked as follows.

```bash
for item in '4 four' '5 five' '6 six'
do
    set -- $item
    python3 -B q8_joint_dual.py q8_star_component_masks.txt "$1" --write "q8_${2}_duals.jsonl.gz"
    python3 -B q8_joint_dual.py q8_star_component_masks.txt "$1" --replay "q8_${2}_duals.jsonl.gz"
done
python3 -B q8_dual_audit.py q8_star_component_masks.txt q8_four_duals.jsonl.gz q8_five_duals.jsonl.gz q8_six_duals.jsonl.gz
```

For two free directions, independent matching and central-square checks
also prove that every size-neutral replacement is the original labelled
graph. Across the 364 cases, the four individual matching problems admit
one product in 349 cases, two in eleven, three in two, and four in two.
Only the original product avoids every central square in each case.
For three free directions, the exact matching and square-branch search
rejects all 728 attempts to reach 683, including 52 cases where the
initial independent matching bound exceeds 682.
