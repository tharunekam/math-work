# Completed six-defect old-row screening

The six-defect old-row condition has now been classified without an UNKNOWN class. Of 4,178 orbits of six missing PG triples (20,358,520 labelled patterns), only four can cover the uncovered old five-sets using at most twelve extra triples. Their combined orbit size is 4,290. This is a necessary condition, not a complete fourteen-point covering construction.

The input is the exact original screen (Git blob 7d1a045f187f0e752cd778117aac995aa6726bac). The new search adds three sound reductions:

* Among distinct maximal row masks, the sum of the largest b residual mask cardinalities is an upper bound for the number of rows any b masks can cover. A repeated mask contributes nothing new. A dominated original mask can be replaced by its dominating mask, so restricting to the maximal distinct masks is safe.
* For every residual row i, coexist[i] is the union of all masks containing i, together with i itself. Greedily choosing i and discarding coexist[i] produces a set of rows no two of which can be covered by the same admissible mask. Its cardinality is a lower bound on the number of needed masks. Greedy choice is not assumed optimal. A packing of size b+1 is sufficient to refute budget b.
* At a branch on an uncovered row, project all masks containing that row onto the current residual rows, deduplicate and remove dominated projections. This preserves existence of a completion. No projected mask used in a preceding branch covers a currently uncovered row, so the remaining masks do not require tracking previous choices. This simplification is safe for the existence screen, NOT for enumerating concrete terminal prefixes (where old triples with equal or dominated old-row masks may affect residual links differently).

As in the initial search, cache failure only after exhaustive contradiction; propagate cutoff as UNKNOWN. The final run had no cutoff. The four surviving masks are 119, 16439, 278579, 540723. Next enumerate concrete raw prefixes for these four classes, and for each test the residual link with budget 23 minus prefix size, as in pg-defect-six-screen.md. No restriction to maximal masks is justified in that subsequent enumeration.

## Execution

In the computations directory:
```sh
python w67_pg_six_packing_patch.py
sed -e 's/limit=2000/limit=1000000/' -e 's/;cout<<"case "/;if(r)cout<<"case "/' w67_pg_six_packing.cpp > w67_pg_six_packing_final.cpp
g++ -std=c++17 -O3 w67_pg_six_packing_final.cpp -o w67_pg_six_packing_final
./w67_pg_six_packing_final > w67_pg_six_packing_final.stdout
```

g++ (Debian 14.2.0-19) 14.2.0, compile and execution exit 0. Patch SHA-256 284dbd007b06ae2f768082f7439ef546a129e6b6af2659b17cf51b06fa645237; Git blob 40ce2e6754952f0bd81d521a9f3ddadd4b4ea361. Generated final C++ SHA-256 373c3a80461dfb7994880ff81fbc87e7ef99b9fb326737db68207d176800d720; Git blob 7f853d39e5b862c3a3ff8d8fbc99426b1b8dd4f6. Full final stdout (388 bytes, 5 lines) archived alongside this note; SHA-256 85d4dd7b517ace75bd0d18966a2fe630d6f553e66745f337c911186463968ec5, Git blob 9ecbd95c4f84fd373beb76f2f5a4603458e7c67d.

The preceding 2,000-node pilot completed with 4161 excluded, three feasible, 14 cutoffs, exit 0; its full 227501-byte stdout is not archived but reproducible, SHA-256 aea640135282b47b863b02d5708b12debbe2c263fb0cf984b4cf6cc805157432. The final complete run supersedes it. No kernel registration of the finite search and no root solution are asserted.
