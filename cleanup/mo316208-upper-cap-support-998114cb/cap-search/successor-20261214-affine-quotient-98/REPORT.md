# Exact affine quotient and CRT coefficient aggregation on frozen C126

Generation 97 completed at 58b43752da35d0d70dd4817312421d42b7b7ff79 with UNKNOWN. Read all 308 actual receipt/result files and checked exact predecessor hashes before claiming. No new formal exclusion follows.

Use the full provenance-verified GF(2) RREF. Each original arc bit is a constant or an affine expression in the free variables. Equal masks share a Boolean representative, possibly complemented; the remaining independent parity equations constrain those representatives. Exact degree, reverse-arc and Hall projection constraints are lifted through the map. For each original integer pole equation aggregate coefficients and constant term before applying the same CRT moduli. Their product exceeds the original absolute-sum bound, so the reduced congruences are exactly equivalent. Exhaustive controls compare every lifted solution with the original rational arithmetic. The old model is not solved again. Physical and 48-path replay and export remain unchanged. UNKNOWN and diagnostic INFEASIBLE are not formal exclusions. Independent external review remains necessary.

{
  "screened": [
    {
      "C": 126,
      "shift": 14,
      "sink": 24,
      "core_id": 3,
      "solver": "Exact CRT degree cover after full affine quotient and coefficient aggregation",
      "formal_exclusion": false,
      "exact_upper_verified": false,
      "cap_full_replay": false,
      "full_problem_solved": false,
      "source_sha256": "bef5ad57567dfd80acf28318e31a0e50dabf6bd5ea014f1c8b4fbcc894d8844a",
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
      "affine_quotient_sha256": "38f9eb50b9c0c18adab05a966c3dc0241f9d3904d9985b8250bf116ee856d448",
      "affine_classes": 4752,
      "affine_free_variables": 4216,
      "remaining_parity_relations": 536,
      "affine_zero_arcs": 151,
      "original_modular_occurrences": 14677,
      "quotient_modular_occurrences": 13521,
      "quotient_modes": {
        "constant": 166,
        "complete_table": 369,
        "automaton": 314,
        "quotient": 151
      },
      "quotient_controls": 48,
      "model_sha256": "97c58464ff9f5c0c140d5121e082352ce85b474da30b201e47b169099e69d30e",
      "hall_sha256": "0b77b522b52b0e551a7f891759aa8e0dd984a6ffeaad364a43cf80e8daa73ff3",
      "channel_poles": 151,
      "fallback_poles": 65,
      "model_variables": 5056,
      "model_constraints": 4126,
      "status": "UNKNOWN",
      "solver_seconds": 180.328588059,
      "branches": 257415,
      "conflicts": 60236,
      "solver_response": "CpSolverResponse summary:\nstatus: UNKNOWN\nobjective: 0\nbest_bound: 0\nintegers: 4461\nbooleans: 80816\nconflicts: 60236\nbranches: 257415\npropagations: 465002974\ninteger_propagations: 25189706\nrestarts: 235\nlp_iterations: 0\nwalltime: 180.329\nusertime: 180.329\ndeterministic_time: 395.83\ngap_integral: 0\n"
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
  "quotient_controls": [
    {
      "test": 0,
      "n": 4,
      "rank": 0,
      "classes": 4,
      "accepted": 1
    },
    {
      "test": 1,
      "n": 8,
      "rank": 1,
      "classes": 8,
      "accepted": 2
    },
    {
      "test": 2,
      "n": 6,
      "rank": 2,
      "classes": 5,
      "accepted": 0
    },
    {
      "test": 3,
      "n": 4,
      "rank": 0,
      "classes": 4,
      "accepted": 1
    },
    {
      "test": 4,
      "n": 4,
      "rank": 2,
      "classes": 3,
      "accepted": 0
    },
    {
      "test": 5,
      "n": 5,
      "rank": 5,
      "classes": 0,
      "accepted": 0
    },
    {
      "test": 6,
      "n": 4,
      "rank": 1,
      "classes": 4,
      "accepted": 1
    },
    {
      "test": 7,
      "n": 6,
      "rank": 5,
      "classes": 1,
      "accepted": 0
    },
    {
      "test": 8,
      "n": 5,
      "rank": 3,
      "classes": 2,
      "accepted": 0
    },
    {
      "test": 9,
      "n": 5,
      "rank": 4,
      "classes": 1,
      "accepted": 0
    },
    {
      "test": 10,
      "n": 5,
      "rank": 1,
      "classes": 5,
      "accepted": 1
    },
    {
      "test": 11,
      "n": 7,
      "rank": 0,
      "classes": 7,
      "accepted": 1
    },
    {
      "test": 12,
      "n": 4,
      "rank": 2,
      "classes": 2,
      "accepted": 0
    },
    {
      "test": 13,
      "n": 3,
      "rank": 2,
      "classes": 1,
      "accepted": 0
    },
    {
      "test": 14,
      "n": 5,
      "rank": 3,
      "classes": 3,
      "accepted": 0
    },
    {
      "test": 15,
      "n": 6,
      "rank": 3,
      "classes": 3,
      "accepted": 0
    },
    {
      "test": 16,
      "n": 7,
      "rank": 4,
      "classes": 4,
      "accepted": 0
    },
    {
      "test": 17,
      "n": 8,
      "rank": 6,
      "classes": 3,
      "accepted": 0
    },
    {
      "test": 18,
      "n": 5,
      "rank": 2,
      "classes": 4,
      "accepted": 1
    },
    {
      "test": 19,
      "n": 2,
      "rank": 1,
      "classes": 1,
      "accepted": 1
    },
    {
      "test": 20,
      "n": 2,
      "rank": 0,
      "classes": 2,
      "accepted": 1
    },
    {
      "test": 21,
      "n": 4,
      "rank": 3,
      "classes": 1,
      "accepted": 1
    },
    {
      "test": 22,
      "n": 6,
      "rank": 3,
      "classes": 3,
      "accepted": 0
    },
    {
      "test": 23,
      "n": 7,
      "rank": 3,
      "classes": 6,
      "accepted": 0
    },
    {
      "test": 24,
      "n": 8,
      "rank": 0,
      "classes": 8,
      "accepted": 2
    },
    {
      "test": 25,
      "n": 3,
      "rank": 2,
      "classes": 1,
      "accepted": 1
    },
    {
      "test": 26,
      "n": 7,
      "rank": 2,
      "classes": 7,
      "accepted": 1
    },
    {
      "test": 27,
      "n": 5,
      "rank": 0,
      "classes": 5,
      "accepted": 2
    },
    {
      "test": 28,
      "n": 7,
      "rank": 1,
      "classes": 6,
      "accepted": 0
    },
    {
      "test": 29,
      "n": 3,
      "rank": 1,
      "classes": 2,
      "accepted": 0
    },
    {
      "test": 30,
      "n": 6,
      "rank": 6,
      "classes": 0,
      "accepted": 0
    },
    {
      "test": 31,
      "n": 6,
      "rank": 4,
      "classes": 2,
      "accepted": 0
    },
    {
      "test": 32,
      "n": 4,
      "rank": 3,
      "classes": 1,
      "accepted": 0
    },
    {
      "test": 33,
      "n": 4,
      "rank": 4,
      "classes": 0,
      "accepted": 0
    },
    {
      "test": 34,
      "n": 6,
      "rank": 5,
      "classes": 1,
      "accepted": 0
    },
    {
      "test": 35,
      "n": 4,
      "rank": 2,
      "classes": 2,
      "accepted": 0
    },
    {
      "test": 36,
      "n": 5,
      "rank": 1,
      "classes": 5,
      "accepted": 0
    },
    {
      "test": 37,
      "n": 4,
      "rank": 2,
      "classes": 3,
      "accepted": 0
    },
    {
      "test": 38,
      "n": 5,
      "rank": 0,
      "classes": 5,
      "accepted": 1
    },
    {
      "test": 39,
      "n": 8,
      "rank": 7,
      "classes": 1,
      "accepted": 0
    },
    {
      "test": 40,
      "n": 6,
      "rank": 4,
      "classes": 3,
      "accepted": 0
    },
    {
      "test": 41,
      "n": 3,
      "rank": 2,
      "classes": 1,
      "accepted": 1
    },
    {
      "test": 42,
      "n": 4,
      "rank": 3,
      "classes": 1,
      "accepted": 0
    },
    {
      "test": 43,
      "n": 5,
      "rank": 1,
      "classes": 5,
      "accepted": 0
    },
    {
      "test": 44,
      "n": 12,
      "rank": 11,
      "classes": 1,
      "accepted": 0
    },
    {
      "test": 45,
      "n": 12,
      "rank": 6,
      "classes": 10,
      "accepted": 0
    },
    {
      "test": 46,
      "n": 12,
      "rank": 1,
      "classes": 12,
      "accepted": 1
    },
    {
      "test": 47,
      "n": 12,
      "rank": 0,
      "classes": 12,
      "accepted": 1
    }
  ],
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
      "solver": "Exact CRT degree cover after full affine quotient and coefficient aggregation",
      "formal_exclusion": false,
      "exact_upper_verified": false,
      "cap_full_replay": false,
      "full_problem_solved": false,
      "source_sha256": "bef5ad57567dfd80acf28318e31a0e50dabf6bd5ea014f1c8b4fbcc894d8844a",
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
      "affine_quotient_sha256": "38f9eb50b9c0c18adab05a966c3dc0241f9d3904d9985b8250bf116ee856d448",
      "affine_classes": 4752,
      "affine_free_variables": 4216,
      "remaining_parity_relations": 536,
      "affine_zero_arcs": 151,
      "original_modular_occurrences": 14677,
      "quotient_modular_occurrences": 13521,
      "quotient_modes": {
        "constant": 166,
        "complete_table": 369,
        "automaton": 314,
        "quotient": 151
      },
      "quotient_controls": 48,
      "model_sha256": "97c58464ff9f5c0c140d5121e082352ce85b474da30b201e47b169099e69d30e",
      "hall_sha256": "0b77b522b52b0e551a7f891759aa8e0dd984a6ffeaad364a43cf80e8daa73ff3",
      "channel_poles": 151,
      "fallback_poles": 65,
      "model_variables": 5056,
      "model_constraints": 4126,
      "status": "UNKNOWN",
      "solver_seconds": 180.328588059,
      "branches": 257415,
      "conflicts": 60236,
      "solver_response": "CpSolverResponse summary:\nstatus: UNKNOWN\nobjective: 0\nbest_bound: 0\nintegers: 4461\nbooleans: 80816\nconflicts: 60236\nbranches: 257415\npropagations: 465002974\ninteger_propagations: 25189706\nrestarts: 235\nlp_iterations: 0\nwalltime: 180.329\nusertime: 180.329\ndeterministic_time: 395.83\ngap_integral: 0\n"
    }
  ]
}

Next: Review the exact quotient map, coefficient aggregation, exhaustive controls and actual solver receipt. If no cap, investigate nonbinary catalogue or modular consistency rather than repeating the quotient model. Diagnostic statuses are not formal exclusions.
