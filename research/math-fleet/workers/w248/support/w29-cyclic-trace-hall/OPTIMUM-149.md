# Exact trace-region optima through prime 149

Independent W248 support; this is **not** a complete MO515077 solution or a Lean verdict. It extends the exact two-pattern criterion in 6011cf1570f0739110b6eea5ca9be5d87781d939.

The new solver builds the hypergraph of forbidden affine triples and quadruples on the nonsplit traces. At each search node the selected set S is independent. Every remaining candidate can individually be added to S. The compatibility graph g excludes a pair x,y exactly when S contains the remaining one vertex of a forbidden triple or the remaining two vertices of a forbidden quadruple. Thus every feasible extension is a clique in g. Choosing x removes all incompatible candidates, updates the graph by removing the pairs in triples containing x and in quadruples containing x and precisely one already-selected vertex, and recurses. This preserves the invariant. A greedy coloring of g partitions candidates into independent color classes; any clique uses at most one vertex per color. Reverse color order branches over all possible last vertices, with the prefix color number an upper bound for every unvisited extension. Cardinality and color pruning therefore cannot omit an improving set. The initial graph is complete, and all forbidden hyperedges are generated and deduplicated by enumerating every nonzero step and every origin. Consequently a completed search gives an exact maximum, not just a lower bound.

Reproduce with GCC C++17:
```sh
g++ -O3 -std=c++17 optimum-colored.cpp -o optimum-colored
./optimum-colored 79 149 > reproduced.jsonl
diff -u optimum-79-149.jsonl reproduced.jsonl
python3 verify-optimum-witnesses.py reproduced.jsonl
```
Tested source SHA256 a0352621679608a391f0fd953ff48013a4fcc2e874a36574da200508b4a049b0. The local runs covered all primes 7..113 and 127..139 in both classes, and 149 in both classes in a restarted run after the longer attempt timed out; no result for 151 was obtained. Across all 64 distinct completed cases, independent Python interval verification checked 1,086,208 comparisons with zero violations, including the older primes 7..73. The attached 28 new rows cover both determinant classes for every prime from 79 through 149. The matrix counts for prime 149 are 149*148*20=441040 and 149*148*21=463092. The same determinant-square-class scaling as in the previous proof applies. The Python verifier certifies feasibility only; the completed exhaustive C++ search certifies the upper bounds. Neither is a native Lean proof or an upstream submission. This support branch avoids changes to the active owner's files.
