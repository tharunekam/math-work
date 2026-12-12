# C96 cycle-aware lookahead and exact failed-state memoization

232 actual candidate receipts reconciled from immutable Git bytes. The exact factorized catalogue must reproduce generation 61. In an uncovered primary column with at most 32 live rows, test each tag-compatible row against the current rollback forest; a zero count is a safe failure, and a nonzero count is only a branching heuristic. Larger columns retain the previous upper-bound counts. At recursion entry the exact covered-column mask determines degree/pole-compatible rows, the canonical connectivity partition determines all future cycle tests, and the two selected midpoint tags determine compatibility. Equal full binary keys have the same feasible continuations. Cache only fully failed states, never interrupted or successful ones, with exact string equality and a 150000-entry cap. Small controls compare with brute-force enumeration; positive candidates still require exact rational and full physical replay. No budget or diagnostic outcome proves exclusion.

{
  "C": 96,
  "shift": 20,
  "sink": 30,
  "core_id": 5,
  "mask": 0,
  "solver": "C96 factorized exact cover with bounded cycle-aware lookahead and exact failed-state memoization",
  "source_sha256": "caa14ebd5e768aa090b0c246fe9cca2442bb05726d5f559f6f82c3ca26d0d107",
  "exact_upper_verified": false,
  "cap_full_replay": false,
  "formal_exclusion": false,
  "full_problem_solved": false,
  "independent_external_review": false,
  "graph_sha256": "79e0edc355a3e6fa4620f8bf0df177566ef99397d55b6f0bfaf85d99b780b14b",
  "model_description_sha256": "d5f5af1b6425765ed809ae57706fa4b687bbdc8f9566953dcb3dcdbddd2a835e",
  "predecessor_model_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "predecessor_catalogue_sha256": "94002fcc2d9b5220be77deef6f5b71f5976da3bf4c7a04d8ce367a0705effe21",
  "predecessor_cpp_sha256": "8eae857c86657d56dfd27cd49480f52d23bb851b54b070613d1d4ec1d781e14b",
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
  "catalogue_seconds": 5.304471938000006,
  "cpp_source_sha256": "45581c50732ed67bd8227edfd00b5cf21f3db5fba14f37e817601970ce286935",
  "cpp_binary_sha256": "19be2f77b8161a86aa805da005288fd216e26690af348a761b978d06acdd7430",
  "new_model_description_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "status": "BUDGET",
  "search": {
    "status": "BUDGET",
    "nodes": 357621,
    "row_trials": 532836,
    "cycle_rejects": 30458,
    "filtered_column_evaluations": 97705,
    "tag_zero_prunes": 806,
    "memo_hits": 0,
    "memo_inserts": 150000,
    "cycle_lookahead_rows": 53702354,
    "cycle_zero_prunes": 6826,
    "max_depth": 14,
    "seconds": 240.111,
    "row_ids": []
  },
  "seconds": 247.269549977
}

Next: Compare cycle-aware zero prunes and exact failed-state memo hits with generation 61; independently replay any exhaustion before treating it as a finite result. A budget, error or diagnostic outcome is not an exclusion.
