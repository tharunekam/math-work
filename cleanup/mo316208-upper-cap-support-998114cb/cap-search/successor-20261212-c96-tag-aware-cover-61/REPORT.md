# C96 tag-aware sparse exact cover

230 actual candidate receipts reconciled from immutable Git bytes. Generation 60 had 435191 rows and 10236349 links, and ended BUDGET. The factorized catalogue must be byte-identical to that checkpoint. A tag-filtered count is the total live vertical row count minus the live rows of a previously selected half, and minus incompatible rows of the opposite half (retaining its matching tag). Cover and uncover update all three counts in inverse order. This is a logical removal for branching, not a new constraint; the row selection guard remains unchanged. The minimum compatible-column heuristic detects zero compatible counts without branching. Small controls compare every active filtered count with a literal vertical-list scan and compare solver results with brute-force subset enumeration. Exact degrees, physical acyclicity, independent rational replay and positive-candidate integration are unchanged. A budget or diagnostic exhaustion is not a formal exclusion.

{
  "C": 96,
  "shift": 20,
  "sink": 30,
  "core_id": 5,
  "mask": 0,
  "solver": "C96 exact factorized S92 sparse cover with dynamically tag-filtered column cardinalities",
  "source_sha256": "3ce52ded9d7a5feafa687a899c8a561c848b94ee0f52f45aad91ecae76575f40",
  "exact_upper_verified": false,
  "cap_full_replay": false,
  "formal_exclusion": false,
  "full_problem_solved": false,
  "independent_external_review": false,
  "graph_sha256": "79e0edc355a3e6fa4620f8bf0df177566ef99397d55b6f0bfaf85d99b780b14b",
  "model_description_sha256": "d5f5af1b6425765ed809ae57706fa4b687bbdc8f9566953dcb3dcdbddd2a835e",
  "predecessor_model_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "predecessor_catalogue_sha256": "94002fcc2d9b5220be77deef6f5b71f5976da3bf4c7a04d8ce367a0705effe21",
  "predecessor_cpp_sha256": "032d0a6b69711def37c12d106e42a88987d540528d82b758130e20c0cc4bd7b8",
  "graph_replay": {
    "poles": 161,
    "arcs": 2229,
    "states": 129117,
    "transitions": 195979,
    "neutral_rows_including_empty": 1066919
  },
  "factorized_catalogue_complete": true,
  "catalogue_sha256": "94002fcc2d9b5220be77deef6f5b71f5976da3bf4c7a04d8ce367a0705effe21",
  "solver_rows": 435191,
  "neutral_paths": 1066919,
  "split_pole": 92,
  "split_layer": 14,
  "midpoint_states": 3078,
  "admitted_half_rows": 95488,
  "sparse_links": 10236349,
  "catalogue_visits": 3755001,
  "catalogue_seconds": 5.8848777729999995,
  "cpp_source_sha256": "8eae857c86657d56dfd27cd49480f52d23bb851b54b070613d1d4ec1d781e14b",
  "cpp_binary_sha256": "a98dd1a96619807207f7b5622f068ac6044ffdcd350967288127432455ca3e57",
  "new_model_description_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "status": "BUDGET",
  "search": {
    "status": "BUDGET",
    "nodes": 464206,
    "row_trials": 657172,
    "cycle_rejects": 18488,
    "filtered_column_evaluations": 162592,
    "tag_zero_prunes": 1374,
    "max_depth": 14,
    "seconds": 240.079,
    "row_ids": []
  },
  "seconds": 248.02319045000002
}

Next: Review the dynamically tag-filtered sparse traversal and compare its actual search-node and prune counts against generation 60; independently replay any exhaustion before treating it as a finite result. A budget, error or diagnostic outcome is not an exclusion.
