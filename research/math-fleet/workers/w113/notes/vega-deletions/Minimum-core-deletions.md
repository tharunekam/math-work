# The exact core-deletion threshold for a three-coloring

For every registered full Vega graph of index $d \ge 2$, the minimum number of core vertices whose removal permits a proper three-coloring is exactly $d-1$. All eight exterior vertices are retained. In Lean the deletion data are a list of inner vertex indices, and the coloring is defined directly on the subtype of surviving vertices. The lower bound also permits repeated deletion entries.

The declaration `VegaColumns.minimum_core_deletions_for_three_colors` proves both halves in one statement. It constructs a length-$d-1$ list with a coloring, and shows that every deletion list with a coloring has length at least $d-1$. [Native Lean source](ColumnDeletionMinimum.lean) · [Compiler and imported-object receipt](native-deletion-minimum.json) · [Original compiler output](native-deletion-minimum.log)

The upper bound deletes the third row. For the lower bound, each deleted vertex touches one column. Starting with the list of all $d$ columns, erasing one marked column reduces the length by at most one. The initial list has no duplicates, so an erased column cannot reappear. With at most $d-2$ deletions, at least two distinct column indices survive; the proof orders these as $a<b$. The map taking the two columns of the index-two graph to $a,b$ preserves its registered adjacency, while fixing its eight exterior vertices. Pulling any proposed three-coloring back to the index-two graph contradicts the checked 13-vertex obstruction. [Induced embedding](Native-column-embedding.md) · [Base obstruction](ThreeColors.lean)

To reproduce with Lean 4.33.1, run from this directory

```sh
python3 verify_deletion_minimum.py --work-dir /tmp/vega-deletion-minimum
```

The verifier authenticates the two imported source files and their native objects, checks the current theorem, and records the original compiler output and the axiom list for each of the three declarations.
