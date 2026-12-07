# CP-SAT adapter for the 30-map upper-cap search

cpsat_search.py translates the reviewed allowed_arc_search.py model into OR-Tools CP-SAT 9.15.6755. It reads the same sparse matrix, variable bounds and zero objective used by the SciPy candidate generator. All finite coefficient and bound values must be exactly integral binary64 values of magnitude below 2⁵³. Each original variable becomes one bounded CP-SAT integer variable in its original position. Each CSR row becomes one exact linear constraint, with one-sided bounds represented by the solver's integer infinity sentinels. No objective is set.

Replacing continuous chain colors and ranks by integers preserves every admissible graph. A completed path can take its source's integer index as its color and consecutive integer ranks on its contracted chains. The upper bounds already include all such ranks. Selected edges preserve color and increase rank by at least one. All original degree, modular charge, selector and terminal constraints carry through unchanged.

The adapter records the reviewed model source hash, lower-choice digest, imported source and engine binary hashes, library versions, serialized model hash, instance parameters, worker count, seed, time limit and actual solver statistics. It loads cap-search/vendor when present, otherwise the installed OR-Tools version must match 9.15.6755. NumPy, SciPy and the same proof inputs as ALLOWED-MODEL.md are required.

```bash
python cap-search/check_cpsat_translation.py
python cap-search/cpsat_search.py 90 4 0 --core-id 0 --build-only --output cap-search/cpsat-results/C90-core0-s4-z0-build
python cap-search/cpsat_search.py 90 4 0 --core-id 0 --seconds 120 --workers 4 --seed 7302 --output cap-search/cpsat-results/C90-core0-s4-z0
```

Use a fresh output prefix for each solve. Omit --core-id for the original motif. The defaults are four search workers, seed zero and 60 seconds. A fixed seed does not guarantee identical search behavior with several workers. The build-only path validates and hashes the complete CP-SAT model without invoking the solver. The independent translation control checks every variable domain, row bound, column and coefficient in the C70 original and C90 core-0 models; its only solver invocations are two one-variable smoke tests.

FEASIBLE and OPTIMAL trigger direct Python-integer checks of every returned variable and source-matrix row. The shared incumbent checker then reconstructs the declared upper map and calls the pinned independent replay. A positive receipt requires exact symbolic residues, directed slots, the selected physical upper wiring and all 48 distinct base permutations with their exact zero costs. The replay retains the complete permutations. Build, solver and replay exceptions are recorded in the final receipt. UNKNOWN, MODEL_INVALID, timeout and INFEASIBLE are diagnostic results. This workflow emits no formal UNSAT certificate or whole-target Lean proof.
