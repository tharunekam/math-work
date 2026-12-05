# Cross-family graph for the semimagic square of cubes

After combining the earlier searches and allowing every recorded quartet to use each of its four entries as pivot, the resulting graph is a forest. It has 386,504 rational vertices, 343,604 edges and 42,900 connected components. A four-cycle would supply the four interior cubes of a candidate additive grid, given its four axis roots. No such configuration occurs among these edges. These data describe a finite search.

Each edge joins positive rational numbers `x,y` for which `x³+y³−1` is a positive rational cube. Vertices are exact fractions in lowest terms. A quartet `w³+z³=x³+y³` with four distinct positive entries gives four edges, one per choice of pivot. The main input graph reconstructs checkpoint 31, including the checkpoint 30 common-twist representations, all 174 bounded seeds in its rank-two search, and its checkpoint 27 multiples. The leaf input reconstructs the 224 center/seed pairs from checkpoint 32. The archive contributes 5,231 recorded height-3,000 edges together with their pivot equivalents. A set comparison verified that the three smaller TSV archives are included in the height-3,000 archive.

| Calculation | Exact count |
|---|---:|
| Reproduced checkpoint 31 edges | 313,308 |
| Reproduced checkpoint 32 edges on their original pivots | 5,768 |
| Archive edges including the pivot equivalents | 20,924 |
| Distinct edges in the first union | 338,488 |
| Wedges whose two edges shared no input source | 4,344 |
| Additional edges from all checkpoint 32 pivots | 5,116 |
| Newly available wedges after those edges were added | 2,562 |

A wedge consists of two adjacent edges. Its endpoints can themselves form an edge only if their closure radicand is a positive rational cube. The first join had 3,843 positive and 501 nonpositive radicands. The pivot expansion added 1,267 positive and 1,295 nonpositive radicands. None of the 5,110 positive radicands was a cube. The counts cover exactly the two disjoint sets of wedges specified in the table.

The search tests the integer numerator over an explicitly cubical denominator, using integer Newton iteration. A second calculation reconstructs the same graph, classifies each tested wedge directly and checks the numerator and denominator of the reduced fraction by integer binary search. The first cycle calculation groups length-two paths by their highest-degree vertex and opposite endpoint. The second independently strips vertices of degree at most one until the graph has no vertices, certifying that it contains no cycle of any length. Both use the same graph constructor.

Run from this directory with Python 3 and its standard library.

```sh
python3 search.py
python3 audit.py
python3 search.py --complete-leaf-pivots
python3 audit.py --complete-leaf-pivots
```

The four outputs match `results.json`, `audit.json`, `pivots.json` and `pivot-audit.json`, respectively. The root theorem still needs either a nine-cell witness or a general impossibility proof.
