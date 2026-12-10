# Four independent starts for the seven-rung obstruction

Session sess-20261210-0059-a615. Build with `g++ -O3 -std=c++17 seven_sparse.cpp -o seven_sparse`, then run `./seven_sparse`. The four prefix labels agree with ClassifierStripTags.lean. The executable uses no canonical cycle test and no prior viability filter. Every branch with no legal continuation must be closed explicitly. A failed lookup of the next fresh label, or a saturated graph that reaches the end of the loop, halts the test with an error.

## Bounds

G ⊆ I ⊆ U bound the incidence relation I in both orientations. A ⊆ D ⊆ P bound the symmetric same-color distance relation D. A known simple odd path of length at most seven forbids an additional edge by girth. The initial seven-step walk detects such paths, including shorter paths padded with backtracks. Each degree-three row of G fixes the actual incidence row. Exact degree four gives the analogous lower and upper saturation rules for D. Four-step walks in G preclude distance, while absence of walks in U forces distance for different vertices.

For x on either side, the sets of witnesses for D I and I D have equal cardinality, at most one by the perfect-root assumption. Let M be the union of G[y] over y in A[x]. These rows must be disjoint. M lies in L, the union of P[b] over b in U[x]. For y in P[x] outside A[x], a known edge G[y,z] is compatible with D[x,y] only if z lies in L outside M. For y in A[x], optional edges from y must also land there. Finally each z in M requires a witness b in U[x] ∩ P[z]. When that set is a singleton both I[x,b] and D[b,z] follow.

## Coverage

At a vertex with fewer than three known neighbors the test branches on a new incident edge. Every currently labeled candidate is covered. Unused labels have no incident edges and do not occur in the rail constraints, so a permutation fixing all used labels carries any unused candidate to the first unused label. The next search state carries only the chosen positive edges and the fixed rail distances. In particular no asymmetric virtual deduction is relied on after a renaming. Each of the twelve refinement rounds is sound in isolation and stopping propagation early only weakens the bounds.

## Numeric outcome

```
left 1 right 1 states 55 leaves 12 depth 33
left 1 right 0 states 20 leaves 1 depth 19
left 0 right 1 states 20 leaves 1 depth 19
left 0 right 0 states 1504 leaves 568 depth 37
```

The total is 1,599 states with 582 negative leaves, including two one-leaf paths. These are numerical results pending a separate Lean replay. The original seven.cpp gives 4,500 states with its original branching rule. This version removes the enumeration of four-element subsets, Hall tests, owner bookkeeping, and repeated girth scans on virtual graphs. The ranking of pivots gives extra priority to already mandated distant pairs and is independent of proof validity.
