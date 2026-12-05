# Induced Vega column embeddings and an explicit three-coloring

For any indices $k,d \ge 2$ and any strictly increasing map from the $k$ columns to the $d$ columns, the registered Vega graph at index $k$ embeds as an induced subgraph at index $d$. The map preserves row numbers, sends column $j$ to $f(j)$, and fixes each of the eight exterior vertices. The last position in the third row is absent. Every third-row source column is strictly before the last source column, so its image is strictly before the last target column even when $f$ skips the final target column.

Two core vertices are adjacent precisely when the ordinary distance of their numbered positions lies in the closed interval from $d$ to $2d-1$. Consequently vertices in the same row are nonadjacent. Across consecutive rows the later column must be at least the earlier column. From the first to the third row the later column must be strictly smaller. A strictly increasing column map preserves and reflects both comparisons. The attachments to the exterior depend only on the row, and the exterior vertices retain their labels. The four ordered adjacency cases are compared byte-for-byte with the hypothesis of the original upstream symmetry lemma. [Registered edge predicate](https://github.com/lefttosolve2/open-math-agents/blob/e49b333098e13e030562f10232bcdb2367e9a9f8/reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.lean#L484-L504)

Deleting the entire third row removes exactly $d-1$ vertices. The two retained rows receive colors 0 and 1. The eight exterior vertices, in their registered order 0 through 7, receive colors $1,0,1,2,0,2,2,1$. Every registered edge between retained vertices has distinct endpoint colors.

| Lean declaration in `VegaColumns` | Certified statement |
| --- | --- |
| `core_row_rule` | The modular rule equals the stated row-and-column comparison for every ordered pair of valid core positions. |
| `embed_injective`, `embed_column`, `embed_exterior` | The map is injective, lifts positions by the specified column map, and fixes all exterior indices. |
| `registered_induced` | For all ordered vertices, registered adjacency of their images holds if and only if the source vertices are adjacent. |
| `proper_after_third_row_deletion` | The displayed three-color assignment is proper on the retained induced subgraph. |
| `deletedAt_removed`, `deletedAt_injective`, `deleted_exactly` | The removed vertices are in bijection with `Fin (d - 1)`. |

The source imports Lean's `Init`. The proof of the exterior color checks uses kernel reduction over eight vertices. Each of the ten recorded theorem axiom lists is in the native receipt. [Lean source](ColumnEmbeddings.lean) · [Compiler receipt](native-column-embedding.json) · [Raw output](native-column-output.txt)

To reproduce, run the following from this directory with Lean 4.33.1 on the path and the pinned upstream repository in `/path/to/open-math-agents`.

```sh
python3 verify_native_columns.py \
  --upstream /path/to/open-math-agents/reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.lean \
  --work-dir /tmp/vega-columns-rebuild
```
