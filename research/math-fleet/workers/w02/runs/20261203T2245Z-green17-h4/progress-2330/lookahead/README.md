# Look-ahead search for Green14.W_3_17.R1.H1.R1.H4

The full counterexample formula remains unresolved. All timed searches below ended. Their output files contain no completed proof of H4.

## Solver and input

This is the source revision of tawSolver 2.6.6 identified in Ahmed, Kullmann and Snevily's paper, Git commit `237cbfc4d9b772a29e125928959af14cb4495d3e`. The source file's Git blob is `dad2b73795d7c41e0b820ce05d7e0938e747ec96`. The paper reports one valid length-278 coloring and 10,258,378,909 search nodes in the ordinary 279-cell upper-bound calculation. The latter calculation took 401,940 seconds on the authors' machine. [Paper, footnote 6 and Table 9](https://arxiv.org/pdf/1102.5433) · [Pinned source](https://github.com/OKullmann/oklibrary/blob/237cbfc4d9b772a29e125928959af14cb4495d3e/Satisfiability/Solvers/TawSolver/tawSolver.cpp)

The official 2.6.6 solver rejects unit clauses. `simplify_units.py` applies the two blue tail units to the original 278-variable, 21,602-clause CNF. It deletes satisfied clauses, removes false literals from surviving clauses and renumbers the variables in increasing order. The surviving original variables are exactly 1 through 276. The residual formula has 21,322 clauses. `simplified.json` gives the mapping.

## Full-target search

| Run | CPU seconds | Nodes | Unit reductions | Result |
|---|---:|---:|---:|---|
| Unmodified 2.6.6, 60-second wall limit | 59.64 | 2,291,491 | 41,794,479 | UNKNOWN |
| Instrumented 2.6.6, 120-second wall limit | 119.38 | 4,665,543 | 84,981,444 | UNKNOWN |

`instrument.py` adds an observation stack to the official source, preserving its branch decisions and search. `frontier.json` identifies the seven completed siblings and the 31 pending cubes at the final checkpoint. The complete binary partition has total dyadic weight one. The weight of the completed siblings is 201057/137438953472. This weight describes the branching paths. Search cost varies by branch. External-solver status alone supplies no proof of the seven completed siblings.

## One independently replayed subcase

The chosen 35-cell cube occurs within the solver's actual search. All 35 corresponding zero-based cells are assumed blue. The file `subtree/replay.json` gives the list in **one-based DIMACS notation**. With those assumptions, the H4-negation formula is unsatisfiable. Equivalently, the H4-negation formula entails the disjunction of the 35 positive literals. The disjunction is nonempty and no original clause subsumes it.

Two separate proof representations establish this local implication.

| Certificate | Size | Independent replay |
|---|---:|---|
| `subtree/lifted.lrat` | 80,175 bytes | 265 RUP additions with 6,453 positive hints |
| `subtree/tree-original-variables.json` | 493 bytes | 44 binary decisions and 45 unit-propagation conflicts |

`replay_cube.py` asks CaDiCaL for a proof under the selected assumptions, slices the proof backward from contradiction, then lifts the negated assumptions onto all relevant added clauses. The resulting RUP derivation refers directly to the original 21,602 input clauses. Its last clause still depends on the cube. The initial reasons include 23 endpoint-pair clauses and two suffix clauses, so the same witnesses cannot be shifted across the interval without further justification.

`small_tree.py` instruments tawSolver to produce a preorder search tree with explicit conflict leaves. It maps decisions back to original variable numbers. `check_subtree.py` independently replays both certificates using the original unmodified CNF. It verifies each LRAT unit hint and every DPLL branch. The replay output is in `subtree/verified.json`. This independent check uses Python. Kernel acceptance and the full unconditional theorem remain outstanding.
