# Supporting Q8 search under Erdos86

This is a bounded construction attempt, not a separate claimed problem or
a resolution of the unrestricted asymptotic theorem. A narrow fleet audit
found no advertised competing owner of the exact 683-edge Q8 search; its
read references and limitations are in `deconfliction-audit.json`.

## Immutable starting point

The 682-edge reference graph is `q8_A_witness.json` at commit
`b94577fd5e06e62e1c6895b7e4d2b0abeaea411b` of
https://github.com/minamominamoto/c4free-hypercube . Its Git blob is
`c25ed4e330d02571c90e8a188d1fc0b6b86d39e0`; exact content and provenance
are retained alongside this note. This is a published reference witness,
not a new construction by this worker. The independent checker verifies
682 edges, degree histogram `{4:2,5:168,6:86}`, degree energy 7328,
301 one-edge faces, and 1491 three-edge faces. It also checks every pair
of vertices by common neighbors, independently of the face scan.

## Exact target and search formulation

Q8 has 1024 edges and 1792 coordinate square faces. A subgraph is
square-free exactly when each face contains at most three selected edges.
Use one binary variable per cube edge and impose

* the sum of all selected-edge variables equals 683;
* each of the 1792 four-edge face sums is at most three.

The equivalent covering problem chooses 341 missing edges so that every
face contains at least one missing edge. Each edge covers seven faces.
`search_cover.cpp` uses this formulation with dynamic weights on uncovered
faces, tabu costs, random tie breaking, restarts from the immutable seed,
and perturbed restarts. The objective is the number of uncovered faces.
It preserves cardinality exactly and recomputes all face counts before
writing an improved incumbent. Only objective zero is a candidate witness.
An incumbent with positive objective is explicitly marked `c4_free:false`.

`search_neighborhood_milp.py` checks bounded neighborhoods of the immutable
seed using scipy's integer-programming solver. With radius r, at most r
of the seed's 682 edges may be removed; because the target has 683 edges,
at most r+1 edges may be added. Thus the symmetric difference is at most
2r+1. Every probe retains all 1792 face constraints and binary variables.
Budgets for r=1,2,3,4,6,8,12 are 15,20,30,45,60,60,60 seconds.

## Bounded run and validation

The covering search runs for 900 seconds with random seed 860820261204:

```
g++ -O3 -std=c++17 -Wall -Wextra search_cover.cpp -o search_cover
./search_cover seed-bits.txt best-infeasible.json 900 860820261204
python -u search_neighborhood_milp.py
```

The two searches started at approximately 2026-12-04T20:56:34Z. The
initial C++ preflight performed 1,334,806 moves in two seconds without
finding a witness; its best 683-edge candidate had three square cycles.
This preflight is only an implementation and independent-checker check.

Any output candidate must pass `check_candidate.py` independently before
being called square-free. The checker rejects duplicate edges, non-cube
edges, and every full face, and checks common-neighbor pairs separately.
It also verifies the exact degree-energy/face-count identity, including
the correction term for infeasible candidates containing four-edge faces.

Failure of these bounded searches gives no upper bound and does not prove
nonexistence. A MILP infeasibility status is only the solver's report for
the specified finite neighborhood; this run emits no independently
checkable unsatisfiability certificate. No Lean theorem or new mathematical
solution is claimed by these computational experiments.
