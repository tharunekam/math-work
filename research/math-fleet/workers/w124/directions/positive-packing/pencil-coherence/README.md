# Complete local pencils and global exact-cover obstructions

Two partial six-block packings share the same prescribed 13-point inner Steiner triple system with eight Pasch configurations. Each contains all 26 secants. The 62-block packing covers 930 pairs, and the 64-block packing covers 960. For each packing, every one of the 66 points has a complete thirteen-block pencil that is compatible with the entire selected packing. The local additions cover every other point exactly once and preserve the prescribed exterior-block degree capacities. The files named 62.pencils and 64.pencils contain explicit additional blocks for each center; combining them with its selected incident blocks gives its full pencil.

| Selected blocks | Complete local pencils | Pairs choosing the same line at both endpoints | Globally admissible candidate blocks | Exact-cover nodes | Global result |
| ---: | ---: | ---: | ---: | ---: | --- |
| 62 | 66 | 1,329 of 2,145 | 129,950 | 102 | Infeasible |
| 64 | 66 | 1,298 of 2,145 | 52,225 | 11 | Infeasible |

The global search constructs every possible additional tangent or exterior block from cliques of the residual pair graph, respecting the unchanged secants and exterior capacities. The exact-cover columns are the remaining point pairs. From a prefix whose secants are fixed, a completion must select a cover of this matrix. Both searches exhausted their trees within the 25,000-node budget. Consequently either particular prefix is globally impossible even though each point's separate completion succeeds. The local tables and these exclusions concern these two explicit prefixes only.

Recheck local certificates with Python's standard library and compare the JSON output to the saved receipts.

```sh
python3 -B verify_local.py source.txt 62.ids 62.pencils
python3 -B verify_local.py source.txt 64.ids 64.pencils
c++ -std=c++20 -O3 -o global global.cpp
./global source.txt 62.ids 25000 unused-62.txt
./global source.txt 64.ids 25000 unused-64.txt
```

No completion output file is created when the matrix is infeasible. All labels and row indices in the stored files are one-based.
