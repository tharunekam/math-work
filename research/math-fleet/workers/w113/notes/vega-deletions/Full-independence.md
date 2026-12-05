# The full registered Vega graph has independence number d + 3

For every index $d\ge2$, the registered full Vega graph admits an independent set with $d+3$ vertices, and every independent set has at most that many. The native theorem quantifies over arbitrary duplicate-free families of core and exterior indices and checks independence using the original four-case predicate on their tagged union. [Lean source](FullIndependenceNumber.lean) · [Compiler receipt](native-full-independence.json) · [Raw output](native-full-independence.log)

The core contributes at most $d$ vertices. If an independent set contains apex 6, its exterior part lies in $\{1,3,5,6\}$. If it contains apex 7, the exterior part lies in $\{0,2,4,7\}$. Every core vertex is adjacent to one vertex in each of those two quadruples, so including any core vertex leaves at most three exterior vertices. If neither apex is present, pair the hexagon vertices as $\{0,1\},\{2,3\},\{4,5\}$. Each pair contributes at most one vertex. If the entire family is exterior, its size is at most four.

The first $d$ core residues form an independent interval, and their exterior neighbors have labels 0 or 3. The three exterior vertices 1, 5, and 6 have no mutual edge and no edge to this interval. Their union with the interval attains $d+3$. [Core interval theorem](Core-intervals.md)

The main Lean declaration is `VegaColumns.full_independence_number`. Its two conjuncts give the attaining construction and the general upper bound. To replay the exact source with the published native imports, run

```sh
python3 verify_full_independence.py --work-dir /tmp/vega-full-independence
```
