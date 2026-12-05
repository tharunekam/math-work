# Sharpness checks on the finite H2 instance

Deleting any one of the 16 vertices leaves a coloring on the remaining ordered points satisfying every surviving fixed sign, all packet conditions, the existence of a monochromatic false 5-set, and the exclusions of a monochromatic true 5-set and false 6-set. In every case both joined-chain alternatives fail. Thus an induced 15-point restriction with its surviving fixed signs cannot prove this H2 result.

Both alternatives in the H2 conclusion are needed as well. One full 16-point coloring satisfies all seven signs and all geometric hypotheses, exhibits joined chains of sizes (5, 3), and has no joined (4, 4) chains. Another exhibits joined (4, 4) chains and has no joined (5, 3) chains. Each individual alternative can therefore fail under the full H2 hypotheses. The proof of their disjunction is in the worker's five submission files.

The JSON files contain the color bits in lexicographic order of 3-subsets of 0 through 15, with the first triple in the least significant bit. The high bits record the SAT solver's auxiliary assignment. The independent geometric reader reconstructs the registry's four-point packet predicate directly, tests every 5- and 6-subset, and groups every chain of each required size by its two endpoints. The full witnesses record a false monochromatic 5-set and the two chains for the surviving conclusion.

Run from this directory with the path to CaDiCaL 2.1.2 in `SOLVER`.

```sh
python3 vertex_deletions.py "$SOLVER" vertex-deletions.json
python3 geometric_models.py vertex-deletions.json geometric-deletions.json
python3 each_disjunct.py "$SOLVER" disjunct-models.json
```
