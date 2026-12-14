# Exact cross-pole GF(2) affine projection on frozen C126

Generation 96 completed at fd9225cfcc304fefbfa4b1b2c3aaeaac71ce7ab8: C64 and C68 diagnostic INFEASIBLE, C126 UNKNOWN. Re-read all 306 actual receipt/result files and verified generation 96 manifest, frozen inputs, exact coefficients, CRT modulus bounds and layered reachability counts. No candidate or new formal exclusion.

The new experiment retains C126/core3/shift14/sink24 and exact CRT equations, and adds necessary GF(2) affine equations. Every physical cap satisfies the degree equations modulo two and each exact integer pole equation modulo two. For each complete Hall-filtered local catalogue, all rows lie in its affine hull over GF(2), computed from differences to one row. Every orthogonal vector gives a necessary affine parity equation. Gaussian elimination combines the degree, pole and catalogue equations, preserving an exact XOR provenance vector. A separate set-symmetric-difference replay checks every basis row and every added cut. At most 600 sparse new cuts, no unchanged search, 180-second candidate budget. 400 exhaustive Boolean controls and 24 actual solver XOR controls are included. Any verified cover follows the existing exact rational, physical, and 48-case replay path. A contradiction in the parity projection is a source-bound necessary-condition certificate to review, not a claimed Lean exclusion. UNKNOWN and diagnostic INFEASIBLE are not formal exclusions. Independent external review remains necessary.

{
  "screened": [
    {
      "C": 126,
      "shift": 14,
      "sink": 24,
      "core_id": 3,
      "solver": "Exact CRT degree cover with certified cross-pole GF(2) affine elimination",
      "formal_exclusion": false,
      "exact_upper_verified": false,
      "cap_full_replay": false,
      "full_problem_solved": false,
      "source_sha256": "e18950f2ae0dc57f7f2da476e33bfc08fca11f2b6f50f3f2bef0cd8222e4d40b",
      "eligible_neutral_degree_cover": false,
      "slots": 107,
      "components": 112,
      "initial_arcs": 11346,
      "retained_arcs": 5267,
      "retained_sha256": "5fb45f72d562c726c8c011f07a957a2d76b086d08f509506674641afa03b18a3",
      "pruning_trace_sha256": "0127260e87d51aca0076d3fd3cc998adc1e0e7a93b4354802d8cf4213bd5923a",
      "crt_catalogue_sha256": "a44329dfce17374d4a09e6d30e91bd96ad4a2ee54b652592e4e6c8de628ead2f",
      "residue_tables": 509,
      "residue_automata": 337,
      "automaton_states": 32606,
      "automaton_transitions": 60471,
      "quotient_rows": 154,
      "gf2_projection_sha256": "3640f222610db138cb1522540946d7faa23617f6c22fc0adc7bc44816bae37f5",
      "gf2_source_rows": 1204,
      "gf2_rank": 1051,
      "gf2_cuts": 600,
      "gf2_cross_row_cuts": 223,
      "gf2_contradiction": false,
      "model_sha256": "16941b12de8202285c8852cf450b11c619a3e649a46e586fc33643203955712e",
      "hall_sha256": "0b77b522b52b0e551a7f891759aa8e0dd984a6ffeaad364a43cf80e8daa73ff3",
      "channel_poles": 151,
      "fallback_poles": 65,
      "model_variables": 5572,
      "model_constraints": 4356,
      "status": "UNKNOWN",
      "solver_seconds": 180.12473632200002,
      "branches": 123378,
      "conflicts": 11867,
      "solver_response": "CpSolverResponse summary:\nstatus: UNKNOWN\nobjective: 0\nbest_bound: 0\nintegers: 4469\nbooleans: 87186\nconflicts: 11867\nbranches: 123378\npropagations: 163695310\ninteger_propagations: 6972367\nrestarts: 74\nlp_iterations: 224804\nwalltime: 180.125\nusertime: 180.125\ndeterministic_time: 216.295\ngap_integral: 0\n"
    }
  ],
  "chosen": [],
  "prior_automaton_review": [
    {
      "C": 64,
      "poles": 81,
      "arcs": 594,
      "tables": 166,
      "quotients": 11,
      "automata": 44,
      "states": 3164,
      "transitions": 5740,
      "catalogue_sha256": "7abbbc0b3f64065d8e54c594630f15f748000eafb1a80430838dd9bdae2323c3"
    },
    {
      "C": 68,
      "poles": 87,
      "arcs": 771,
      "tables": 187,
      "quotients": 18,
      "automata": 52,
      "states": 4021,
      "transitions": 7360,
      "catalogue_sha256": "9894c3375ee433c45e09d7f94482e8ff182199d2e5d55a74536a28b88dea2212"
    },
    {
      "C": 126,
      "poles": 216,
      "arcs": 5267,
      "tables": 509,
      "quotients": 154,
      "automata": 337,
      "states": 32606,
      "transitions": 60471,
      "catalogue_sha256": "a44329dfce17374d4a09e6d30e91bd96ad4a2ee54b652592e4e6c8de628ead2f"
    }
  ],
  "prior_crt_review": [
    {
      "C": 108,
      "poles": 180,
      "arcs": 3367,
      "tables": 418,
      "quotients": 323,
      "automaton_eligible": 217,
      "catalogue_sha256": "3234fdf5d05d5fa9d1670b907290e78896196d9742388b70d8a2079108eb8dca",
      "pruning_sha256": "80ea0fdd2201cd72027151493d3e2769494c803abd124fe87c2cf0891496498a"
    },
    {
      "C": 116,
      "poles": 201,
      "arcs": 3980,
      "tables": 465,
      "quotients": 380,
      "automaton_eligible": 257,
      "catalogue_sha256": "3aa4bd5ccf7441895db806441879a0d278cc2805e0c2c18ee0d87374f62a7de8",
      "pruning_sha256": "18cc928931b3cd7be7825597926ca5c444a3dc4ab64392cca28c2558e6ec79d0"
    }
  ],
  "gf2_controls": 400,
  "forest_controls": {
    "exhaustive_subsets": 64,
    "feasible_forests": 13
  },
  "controls": {
    "diverse_window_tests": 572,
    "diverse_window_feasible_covers": 109,
    "row_matching_tests": 327,
    "row_matching_negative": 0,
    "row_matching_positive": 0,
    "row_matching_dead": 0,
    "whole_row_tests": 2817,
    "whole_row_negative": 22,
    "whole_row_positive": 501,
    "whole_row_dead": 2490,
    "cases": 240,
    "feasible_covers": 109,
    "negative_cuts": 1190,
    "positive_implications": 839,
    "unary": 1223,
    "closure_negative": 196,
    "closure_positive": 483,
    "closure_unary": 166,
    "implication_fixture_covers": 16,
    "forward_chain_fixture": true,
    "absent_consequent_fixture": true,
    "forced_cycle_fixture": true,
    "contradictory_slot_fixture": true
  },
  "results": [
    {
      "C": 126,
      "shift": 14,
      "sink": 24,
      "core_id": 3,
      "solver": "Exact CRT degree cover with certified cross-pole GF(2) affine elimination",
      "formal_exclusion": false,
      "exact_upper_verified": false,
      "cap_full_replay": false,
      "full_problem_solved": false,
      "source_sha256": "e18950f2ae0dc57f7f2da476e33bfc08fca11f2b6f50f3f2bef0cd8222e4d40b",
      "eligible_neutral_degree_cover": false,
      "slots": 107,
      "components": 112,
      "initial_arcs": 11346,
      "retained_arcs": 5267,
      "retained_sha256": "5fb45f72d562c726c8c011f07a957a2d76b086d08f509506674641afa03b18a3",
      "pruning_trace_sha256": "0127260e87d51aca0076d3fd3cc998adc1e0e7a93b4354802d8cf4213bd5923a",
      "crt_catalogue_sha256": "a44329dfce17374d4a09e6d30e91bd96ad4a2ee54b652592e4e6c8de628ead2f",
      "residue_tables": 509,
      "residue_automata": 337,
      "automaton_states": 32606,
      "automaton_transitions": 60471,
      "quotient_rows": 154,
      "gf2_projection_sha256": "3640f222610db138cb1522540946d7faa23617f6c22fc0adc7bc44816bae37f5",
      "gf2_source_rows": 1204,
      "gf2_rank": 1051,
      "gf2_cuts": 600,
      "gf2_cross_row_cuts": 223,
      "gf2_contradiction": false,
      "model_sha256": "16941b12de8202285c8852cf450b11c619a3e649a46e586fc33643203955712e",
      "hall_sha256": "0b77b522b52b0e551a7f891759aa8e0dd984a6ffeaad364a43cf80e8daa73ff3",
      "channel_poles": 151,
      "fallback_poles": 65,
      "model_variables": 5572,
      "model_constraints": 4356,
      "status": "UNKNOWN",
      "solver_seconds": 180.12473632200002,
      "branches": 123378,
      "conflicts": 11867,
      "solver_response": "CpSolverResponse summary:\nstatus: UNKNOWN\nobjective: 0\nbest_bound: 0\nintegers: 4469\nbooleans: 87186\nconflicts: 11867\nbranches: 123378\npropagations: 163695310\ninteger_propagations: 6972367\nrestarts: 74\nlp_iterations: 224804\nwalltime: 180.125\nusertime: 180.125\ndeterministic_time: 216.295\ngap_integral: 0\n"
    }
  ]
}

Next: Review the actual affine projection certificates and solver receipt. If no verified cap, assess the sparse cross-row consequences before choosing a distinct next construction experiment. Diagnostic statuses are not formal exclusions.
