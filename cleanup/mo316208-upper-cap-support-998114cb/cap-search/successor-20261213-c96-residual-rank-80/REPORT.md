## C96 bounded residual graphic-rank propagation and fresh frontier

Generation 79 reconciled 266 receipts and passed 512 controls. Its adaptive deep run visited 123 tags (115 new), reached 42/77 physical edges and exhausted 25 partitions diagnostically, restoring throughput to 303441 nodes without a cap. The cumulative frontier is 1667/3078, 584 diagnostically exhausted. This successor checks all 268 actual candidate receipts and frozen model/catalogue/graph/source bytes before acquiring a fresh claim. It verifies that each row covers two distinct original degree slots per physical edge, excluding the two midpoint anchor columns. A remaining exact cover must add precisely half the remaining degree-slot count in edges, all acyclic with the chosen forest. Contract that forest and form the union of candidate edges in every live tag-compatible row incident to an uncovered degree slot. Its graphic rank upper-bounds the number of additional edges in any completion. A complete scan with insufficient rank proves only a local search obstruction; saturation or a 4096-incidence scan abort makes no deduction. This adds an optional rank screen from 28 physical edges, retaining generation79's adaptive secondary projection from 24 edges. New tags are prioritized, all partitions retained, with 2048-node slices and 240-second budget. Replay the 512 previous controls and 30 rank-specific exact oracle controls. No independent external review or formal exclusion is claimed.

{
  "C": 96,
  "shift": 20,
  "sink": 30,
  "core_id": 5,
  "mask": 0,
  "solver": "C96 factorized exact cover with bounded residual graphic rank and fresh frontier",
  "source_sha256": "4b05a9ce2ba9dff08264f3a770170e898c7eb7b0a702eabc2cf93cb178a4d9ad",
  "exact_upper_verified": false,
  "cap_full_replay": false,
  "formal_exclusion": false,
  "full_problem_solved": false,
  "independent_external_review": false,
  "graph_sha256": "79e0edc355a3e6fa4620f8bf0df177566ef99397d55b6f0bfaf85d99b780b14b",
  "model_description_sha256": "d5f5af1b6425765ed809ae57706fa4b687bbdc8f9566953dcb3dcdbddd2a835e",
  "predecessor_model_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "predecessor_catalogue_sha256": "94002fcc2d9b5220be77deef6f5b71f5976da3bf4c7a04d8ce367a0705effe21",
  "predecessor_cpp_sha256": "8d0309e76e4b9adae435b078c2bcddaf078d63437e03501c7a1295b35d0c1325",
  "tag_slice_nodes": 2048,
  "degree_projection_min_physical_edges": 24,
  "residual_rank_min_physical_edges": 28,
  "residual_rank_max_scans": 4096,
  "tag_order": "unvisited first then unfinished then diagnostic exhaustions, all retained",
  "prior_tag_outcomes": {
    "exhausted": 584,
    "deferred": 1073,
    "interrupted": 10,
    "unvisited": 1411
  },
  "root_pair_budget": 2000000,
  "pole_hall_max_raw_domain": 16,
  "pole_hall_max_groups": 16,
  "value_order": "unchanged generation76 scarcity and edge ordering",
  "matching_support": "Unchanged exact pole matching and reservation; secondary-column projection postponed until 24 physical edges on full catalogue. Tiny correctness controls keep projection enabled.",
  "audit_manifest_sha256": "f7ab25665b269d7d37a06208ec1eabdf281ca2f55130e52010919f6fc2a208d1",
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
  "catalogue_seconds": 5.771689849000012,
  "cpp_source_sha256": "356374140678490e2dfe9e4c9f6fc1b9b6a165b6d16ac077cf80e1e14c7eec98",
  "cpp_binary_sha256": "d25b71a0dab3041994632859ead23f8e9aa89cefef9ffc141b9c3101773670a5",
  "new_model_description_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "status": "BUDGET",
  "search": {
    "status": "BUDGET",
    "nodes": 228923,
    "row_trials": 229575,
    "cycle_rejects": 671,
    "filtered_column_evaluations": 34666875,
    "tag_zero_prunes": 1381,
    "memo_hits": 0,
    "memo_inserts": 0,
    "cycle_lookahead_rows": 15903208,
    "cycle_zero_prunes": 4310,
    "pair_checks": 24542836,
    "pair_removed": 850313,
    "pair_zero_prunes": 40157,
    "pair_calls": 228833,
    "root_pair_checks": 726662,
    "root_pair_domains": 3078,
    "root_compatible_pairs": 726662,
    "root_pair_empty_tags": 0,
    "root_pair_unsupported_rows": 0,
    "root_pair_applied": 0,
    "root_pair_restored": 0,
    "joint_calls": 157660,
    "joint_nodes": 2611059,
    "joint_removed": 76357,
    "joint_zero_prunes": 238,
    "joint_budget": 0,
    "inherited_removed": 35967462,
    "inherited_restored": 35967462,
    "intersection_hits": 95954973,
    "joint_implication_hits": 61593622,
    "promoted_columns": 336986,
    "demoted_columns": 336986,
    "closure_rounds": 307384,
    "closure_zero_prunes": 68872,
    "midpoint_anchor0": 155,
    "midpoint_anchor1": 156,
    "initial_common_tags": 3078,
    "midpoint_zero_prunes": 0,
    "midpoint_hidden_rows": 0,
    "midpoint_scans": 0,
    "promoted_branch_nodes": 15,
    "pole_hall_calls": 212254,
    "pole_hall_prunes": 54099,
    "pole_hall_groups": 1164559,
    "degree_hall_calls": 55287,
    "degree_hall_prunes": 1852,
    "degree_hall_removed": 65983,
    "degree_hall_forced": 87840,
    "degree_hall_reserved": 436502,
    "degree_hall_replays": 0,
    "reservation_scans": 1735119,
    "reservation_removed": 797388,
    "matching_forced": 261215,
    "matching_removed": 83125,
    "matching_replays": 0,
    "rank_enabled": 1,
    "rank_calls": 197,
    "rank_prunes": 0,
    "rank_aborts": 0,
    "rank_scans": 9023,
    "max_physical_edges": 38,
    "ordered_branch_nodes": 55703,
    "max_depth": 9,
    "seconds": 240.079,
    "row_ids": [],
    "tag_trial_log": [
      [
        12561,
        2048,
        "DEFERRED"
      ],
      [
        12629,
        2048,
        "DEFERRED"
      ],
      [
        12647,
        1010,
        "EXHAUSTED"
      ],
      [
        13109,
        2048,
        "DEFERRED"
      ],
      [
        13223,
        1938,
        "EXHAUSTED"
      ],
      [
        13275,
        2048,
        "DEFERRED"
      ],
      [
        15099,
        2048,
        "DEFERRED"
      ],
      [
        15211,
        2048,
        "DEFERRED"
      ],
      [
        13325,
        2048,
        "DEFERRED"
      ],
      [
        14045,
        2048,
        "DEFERRED"
      ],
      [
        14097,
        2048,
        "DEFERRED"
      ],
      [
        14577,
        2048,
        "DEFERRED"
      ],
      [
        14601,
        2048,
        "DEFERRED"
      ],
      [
        14909,
        2048,
        "DEFERRED"
      ],
      [
        15033,
        2048,
        "DEFERRED"
      ],
      [
        15150,
        2048,
        "DEFERRED"
      ],
      [
        12801,
        2048,
        "DEFERRED"
      ],
      [
        12854,
        2048,
        "DEFERRED"
      ],
      [
        13377,
        2048,
        "DEFERRED"
      ],
      [
        12786,
        2048,
        "DEFERRED"
      ],
      [
        12956,
        2048,
        "DEFERRED"
      ],
      [
        14414,
        2048,
        "DEFERRED"
      ],
      [
        14654,
        2048,
        "DEFERRED"
      ],
      [
        14706,
        2048,
        "DEFERRED"
      ],
      [
        14966,
        2048,
        "DEFERRED"
      ],
      [
        12668,
        2048,
        "DEFERRED"
      ],
      [
        12906,
        2048,
        "DEFERRED"
      ],
      [
        13694,
        2048,
        "DEFERRED"
      ],
      [
        14106,
        2048,
        "DEFERRED"
      ],
      [
        14756,
        2048,
        "DEFERRED"
      ],
      [
        12720,
        2048,
        "DEFERRED"
      ],
      [
        13008,
        2048,
        "DEFERRED"
      ],
      [
        13386,
        2048,
        "DEFERRED"
      ],
      [
        14880,
        2048,
        "DEFERRED"
      ],
      [
        14867,
        1830,
        "EXHAUSTED"
      ],
      [
        12883,
        1961,
        "EXHAUSTED"
      ],
      [
        13053,
        1628,
        "EXHAUSTED"
      ],
      [
        14478,
        2048,
        "DEFERRED"
      ],
      [
        14580,
        2048,
        "DEFERRED"
      ],
      [
        13034,
        2048,
        "DEFERRED"
      ],
      [
        13450,
        2048,
        "DEFERRED"
      ],
      [
        14170,
        2048,
        "DEFERRED"
      ],
      [
        13136,
        2048,
        "DEFERRED"
      ],
      [
        13758,
        2048,
        "DEFERRED"
      ],
      [
        13860,
        2048,
        "DEFERRED"
      ],
      [
        14650,
        2048,
        "DEFERRED"
      ],
      [
        13856,
        2048,
        "DEFERRED"
      ],
      [
        14694,
        2048,
        "DEFERRED"
      ],
      [
        14796,
        2048,
        "DEFERRED"
      ],
      [
        12886,
        2048,
        "DEFERRED"
      ],
      [
        14428,
        2048,
        "DEFERRED"
      ],
      [
        12587,
        1296,
        "EXHAUSTED"
      ],
      [
        12655,
        1266,
        "EXHAUSTED"
      ],
      [
        14747,
        1596,
        "EXHAUSTED"
      ],
      [
        14923,
        1486,
        "EXHAUSTED"
      ],
      [
        14133,
        2048,
        "DEFERRED"
      ],
      [
        14369,
        2048,
        "DEFERRED"
      ],
      [
        13071,
        1449,
        "EXHAUSTED"
      ],
      [
        13173,
        2048,
        "DEFERRED"
      ],
      [
        13723,
        1999,
        "EXHAUSTED"
      ],
      [
        14443,
        1483,
        "EXHAUSTED"
      ],
      [
        14609,
        2048,
        "DEFERRED"
      ],
      [
        13345,
        2048,
        "DEFERRED"
      ],
      [
        13413,
        2048,
        "DEFERRED"
      ],
      [
        14622,
        2048,
        "DEFERRED"
      ],
      [
        13222,
        2048,
        "DEFERRED"
      ],
      [
        13284,
        2048,
        "DEFERRED"
      ],
      [
        13918,
        2048,
        "DEFERRED"
      ],
      [
        13942,
        2048,
        "DEFERRED"
      ],
      [
        14724,
        2048,
        "DEFERRED"
      ],
      [
        14020,
        2048,
        "DEFERRED"
      ],
      [
        13198,
        2048,
        "DEFERRED"
      ],
      [
        14074,
        2048,
        "DEFERRED"
      ],
      [
        13300,
        2048,
        "DEFERRED"
      ],
      [
        13610,
        2048,
        "DEFERRED"
      ],
      [
        12695,
        1519,
        "EXHAUSTED"
      ],
      [
        15252,
        2048,
        "DEFERRED"
      ],
      [
        14735,
        2048,
        "DEFERRED"
      ],
      [
        12935,
        1546,
        "EXHAUSTED"
      ],
      [
        13089,
        2048,
        "DEFERRED"
      ],
      [
        14831,
        2048,
        "DEFERRED"
      ],
      [
        14837,
        2048,
        "DEFERRED"
      ],
      [
        12987,
        2048,
        "DEFERRED"
      ],
      [
        13037,
        2048,
        "DEFERRED"
      ],
      [
        13923,
        2048,
        "DEFERRED"
      ],
      [
        14231,
        2048,
        "DEFERRED"
      ],
      [
        14787,
        2048,
        "DEFERRED"
      ],
      [
        14933,
        2048,
        "DEFERRED"
      ],
      [
        13203,
        2048,
        "DEFERRED"
      ],
      [
        13511,
        2048,
        "DEFERRED"
      ],
      [
        14385,
        2048,
        "DEFERRED"
      ],
      [
        14625,
        2048,
        "DEFERRED"
      ],
      [
        13176,
        2048,
        "DEFERRED"
      ],
      [
        13244,
        2048,
        "DEFERRED"
      ],
      [
        13665,
        2048,
        "DEFERRED"
      ],
      [
        13742,
        2048,
        "DEFERRED"
      ],
      [
        14056,
        2048,
        "DEFERRED"
      ],
      [
        13554,
        2048,
        "DEFERRED"
      ],
      [
        14130,
        2048,
        "DEFERRED"
      ],
      [
        14222,
        2048,
        "DEFERRED"
      ],
      [
        14274,
        2048,
        "DEFERRED"
      ],
      [
        13410,
        2048,
        "DEFERRED"
      ],
      [
        13502,
        2048,
        "DEFERRED"
      ],
      [
        13964,
        2048,
        "DEFERRED"
      ],
      [
        13794,
        2048,
        "DEFERRED"
      ],
      [
        12739,
        843,
        "EXHAUSTED"
      ],
      [
        14315,
        1904,
        "EXHAUSTED"
      ],
      [
        15273,
        1060,
        "EXHAUSTED"
      ],
      [
        12807,
        934,
        "EXHAUSTED"
      ],
      [
        12977,
        2048,
        "DEFERRED"
      ],
      [
        15069,
        1469,
        "EXHAUSTED"
      ],
      [
        13297,
        2048,
        "DEFERRED"
      ],
      [
        14761,
        2048,
        "DEFERRED"
      ],
      [
        14873,
        2048,
        "DEFERRED"
      ],
      [
        14574,
        2048,
        "DEFERRED"
      ],
      [
        13066,
        2048,
        "DEFERRED"
      ],
      [
        14814,
        2048,
        "DEFERRED"
      ],
      [
        13168,
        2,
        "BUDGET"
      ]
    ],
    "tag_edge_coverage": [
      [
        12561,
        32
      ],
      [
        12629,
        33
      ],
      [
        12647,
        31
      ],
      [
        13109,
        34
      ],
      [
        13223,
        37
      ],
      [
        13275,
        35
      ],
      [
        15099,
        32
      ],
      [
        15211,
        34
      ],
      [
        13325,
        38
      ],
      [
        14045,
        37
      ],
      [
        14097,
        34
      ],
      [
        14577,
        34
      ],
      [
        14601,
        34
      ],
      [
        14909,
        34
      ],
      [
        15033,
        33
      ],
      [
        15150,
        36
      ],
      [
        12801,
        35
      ],
      [
        12854,
        31
      ],
      [
        13377,
        34
      ],
      [
        12786,
        35
      ],
      [
        12956,
        31
      ],
      [
        14414,
        33
      ],
      [
        14654,
        33
      ],
      [
        14706,
        35
      ],
      [
        14966,
        36
      ],
      [
        12668,
        33
      ],
      [
        12906,
        36
      ],
      [
        13694,
        34
      ],
      [
        14106,
        33
      ],
      [
        14756,
        34
      ],
      [
        12720,
        34
      ],
      [
        13008,
        34
      ],
      [
        13386,
        34
      ],
      [
        14880,
        35
      ],
      [
        14867,
        33
      ],
      [
        12883,
        31
      ],
      [
        13053,
        32
      ],
      [
        14478,
        35
      ],
      [
        14580,
        33
      ],
      [
        13034,
        36
      ],
      [
        13450,
        33
      ],
      [
        14170,
        34
      ],
      [
        13136,
        35
      ],
      [
        13758,
        36
      ],
      [
        13860,
        33
      ],
      [
        14650,
        36
      ],
      [
        13856,
        37
      ],
      [
        14694,
        34
      ],
      [
        14796,
        33
      ],
      [
        12886,
        33
      ],
      [
        14428,
        34
      ],
      [
        12587,
        34
      ],
      [
        12655,
        32
      ],
      [
        14747,
        35
      ],
      [
        14923,
        32
      ],
      [
        14133,
        37
      ],
      [
        14369,
        33
      ],
      [
        13071,
        35
      ],
      [
        13173,
        37
      ],
      [
        13723,
        36
      ],
      [
        14443,
        33
      ],
      [
        14609,
        35
      ],
      [
        13345,
        35
      ],
      [
        13413,
        36
      ],
      [
        14622,
        34
      ],
      [
        13222,
        34
      ],
      [
        13284,
        35
      ],
      [
        13918,
        35
      ],
      [
        13942,
        35
      ],
      [
        14724,
        34
      ],
      [
        14020,
        35
      ],
      [
        13198,
        32
      ],
      [
        14074,
        33
      ],
      [
        13300,
        33
      ],
      [
        13610,
        34
      ],
      [
        12695,
        32
      ],
      [
        15252,
        34
      ],
      [
        14735,
        33
      ],
      [
        12935,
        34
      ],
      [
        13089,
        35
      ],
      [
        14831,
        32
      ],
      [
        14837,
        33
      ],
      [
        12987,
        34
      ],
      [
        13037,
        34
      ],
      [
        13923,
        35
      ],
      [
        14231,
        35
      ],
      [
        14787,
        34
      ],
      [
        14933,
        34
      ],
      [
        13203,
        35
      ],
      [
        13511,
        34
      ],
      [
        14385,
        34
      ],
      [
        14625,
        35
      ],
      [
        13176,
        34
      ],
      [
        13244,
        34
      ],
      [
        13665,
        35
      ],
      [
        13742,
        35
      ],
      [
        14056,
        37
      ],
      [
        13554,
        36
      ],
      [
        14130,
        36
      ],
      [
        14222,
        35
      ],
      [
        14274,
        35
      ],
      [
        13410,
        35
      ],
      [
        13502,
        36
      ],
      [
        13964,
        36
      ],
      [
        13794,
        36
      ],
      [
        12739,
        34
      ],
      [
        14315,
        34
      ],
      [
        15273,
        34
      ],
      [
        12807,
        36
      ],
      [
        12977,
        35
      ],
      [
        15069,
        34
      ],
      [
        13297,
        34
      ],
      [
        14761,
        33
      ],
      [
        14873,
        34
      ],
      [
        14574,
        33
      ],
      [
        13066,
        35
      ],
      [
        14814,
        35
      ],
      [
        13168,
        8
      ]
    ]
  },
  "seconds": 247.912435119
}

Next: Measure exact residual rank prunes and overhead versus generation79; if ineffective, assess fresh geometry or different residual cuts. BUDGET is not an exclusion.
