# MO316208 compact search over 30 upper maps

allowed_arc_search.py uses a single binary selector shared across the six upper exits. It accepts the archived forward family of 30 maps for which lower records cover all 48 phase/spin cases. It supports the original eleven-edge motif and each of the six alternative neutral HH corrections in triage-upper/eight-corrections.json. The four bridges and their directed low slots are fixed. The translation, high sink and width must have the same parity. The six alternatives are checked for neutral pole coefficients and even high-to-high differences after translation.

## Model

The source order is low2, low4, up0.0, up0.1, up2.0, up2.1. The exit order is sink, low1, low4, down1.0, down1.1, down1.2. For each allowed U, its selector y_U is binary and the sum of all 30 selectors is one. Source i has color i. Exit j has color Σ U⁻¹(j) y_U, using the same selectors at every exit.

The fixed directed graph contains the bulk-front segments, translated motif and sink exit. It has distinct terminals for the two roles of low4. The search contracts each acyclic maximal fixed chain. An upper map is eligible only when it carries **every** already-connected source to its actual exit. A new HH arc is allowed to connect two distinct chains only if any newly completed terminal pair agrees with a map already eligible for the entire fixed graph. All remaining high directed slots require exactly one edge. A chosen arc preserves the chain color and increases its rank. Thus every integral completion consists of six paths and their common selected U determines all six destinations.

The compact model generates a binary variable for each remaining supported directed HH arc. It reuses the reviewed exact modular support filter and the prime-power pole equations. Fractions are scaled in Python integer arithmetic and only small residues enter the MILP. At most one orientation of a high pair is permitted. The implementation has no fixed-U admissibility predicate, central-edge exception or complete-row enumeration. Numerical infeasibility and timeouts remain diagnostics.

## Inputs and execution

Run from the common root containing cap-search, triage-upper and allowed-upper. Python requires NumPy and SciPy with scipy.optimize.milp and scipy.sparse.coo_array. The candidate generator imports cap-search/arc_search.py, triage-upper/port_filter.py, triage-upper/odd_relations.py and cap_replay_review.py. The archived selector file is allowed-upper/allowed_maps.json. Alternative cores use triage-upper/eight-corrections.json. Positive-candidate checking additionally requires allowed-upper/replay_allowed.py and its archived lower data, including witness_choices.json. The canonical sorted set of maps has SHA-256 480344a6b9bdcaa582030e4114030cb9eb4a08c179daa96020894a20178bbcb2. The 1,440 lower choices file has SHA-256 8c035e7069149e7a7adaed13c6b3b8afb2c842dcac42b9286dbaef853c9d8cdb.

```bash
python cap-search/check_allowed_arc_model.py
python cap-search/allowed_arc_search.py 90 4 0 --core-id 0 --build-only --output cap-search/allowed-results/C90-core0-s4-z0-build
python cap-search/allowed_arc_search.py 90 4 0 --core-id 0 --seconds 60 --output cap-search/allowed-results/C90-core0-s4-z0
```

Use a fresh output prefix per run. Omitting --core-id selects the original motif. A build-only receipt records model construction and never invokes the solver. For an incumbent the generator checks arc and selector integrality, writes the encoded candidate, and calls replay_allowed(C,sink,edges). It requires the independently reconstructed upper map to equal the selected map and requires 48 complete concrete permutations at C+38 through C+85. The final receipt records build, solver or replay failures. Only exact replay can set exact_replay_passed to true. A successful finite replay still requires the separate full-target proof work.
