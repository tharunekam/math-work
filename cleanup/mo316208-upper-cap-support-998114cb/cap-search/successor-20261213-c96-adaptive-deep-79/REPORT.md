## C96 adaptive secondary projection and deeper high-coverage partition search

Generation 78 reconciled 264 receipts and passed 512 controls. It reached 42/77 edges on tag 14060, but visited only 85 tags (162820 nodes) compared with 145 (277743 nodes) in generation 77. The secondary projection rejected 1748 nodes in 109352 calls; it also removed 87068 unsupported rows and made 679233 reservation deletions. Cumulative distinct coverage is 1552/3078 with 559 diagnostic exhaustions. This successor checks all 266 actual historical candidate receipts, immutable model/catalogue/graph/source bytes and current ownership before any candidate job. It keeps the same exact cover and pole matching; on the large catalogue, skips the optional secondary projection until 24 physical edges have been chosen. Omitting a necessary-condition test cannot exclude any solution; all exact cover, tag and physical cycle checks remain intact. It gives the eight highest-edge-coverage unfinished tags newly visited by generation 78 16384-node slices, ordered by observed coverage, then unvisited tags and remaining prior tags at 2048 nodes. This is candidate-first scheduling, not a cut or exclusion. The existing 512 oracle controls retain all projection checks. The 240-second budget remains. No independent external review or formal exclusion is claimed.

{
  "C": 96,
  "shift": 20,
  "sink": 30,
  "core_id": 5,
  "mask": 0,
  "solver": "C96 factorized exact cover with adaptive degree Hall and deep high-coverage partitions",
  "source_sha256": "2711b8a496580e67f560b7658a41c3fb2b13eee234c4acb46bad84af98d72d4c",
  "exact_upper_verified": false,
  "cap_full_replay": false,
  "formal_exclusion": false,
  "full_problem_solved": false,
  "independent_external_review": false,
  "graph_sha256": "79e0edc355a3e6fa4620f8bf0df177566ef99397d55b6f0bfaf85d99b780b14b",
  "model_description_sha256": "d5f5af1b6425765ed809ae57706fa4b687bbdc8f9566953dcb3dcdbddd2a835e",
  "predecessor_model_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "predecessor_catalogue_sha256": "94002fcc2d9b5220be77deef6f5b71f5976da3bf4c7a04d8ce367a0705effe21",
  "predecessor_cpp_sha256": "3e8ff0c410e4fefc0c49c1c22d5d255effaf2c0ddab0f871ecd21ff8cb376bab",
  "tag_slice_nodes": 2048,
  "deep_slice_nodes": 16384,
  "deep_tags": {
    "14060": 42,
    "13422": 38,
    "14257": 38,
    "14697": 38,
    "13598": 37,
    "13656": 37,
    "14150": 37,
    "15027": 37
  },
  "degree_projection_min_physical_edges": 24,
  "tag_order": "eight best unfinished generation78 tags first, then unvisited, then other unfinished, then diagnostically exhausted; all retained",
  "prior_tag_outcomes": {
    "exhausted": 559,
    "deferred": 984,
    "interrupted": 9,
    "unvisited": 1526
  },
  "root_pair_budget": 2000000,
  "pole_hall_max_raw_domain": 16,
  "pole_hall_max_groups": 16,
  "value_order": "unchanged generation76 scarcity and edge ordering",
  "matching_support": "Unchanged exact pole matching and reservation; secondary-column projection postponed until 24 physical edges on full catalogue. Tiny correctness controls keep projection enabled.",
  "audit_manifest_sha256": "c05de41278ba4fdd6c437484ca97211ded240c122626936ae0223a5d6baab510",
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
  "catalogue_seconds": 3.2371447560000064,
  "cpp_source_sha256": "8d0309e76e4b9adae435b078c2bcddaf078d63437e03501c7a1295b35d0c1325",
  "cpp_binary_sha256": "c2ca8da0eb9cea4432c932da5ad810eb17a056c0c4861bf80a8eb3f7ba706873",
  "new_model_description_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "status": "BUDGET",
  "search": {
    "status": "BUDGET",
    "nodes": 303441,
    "row_trials": 304540,
    "cycle_rejects": 1124,
    "filtered_column_evaluations": 42995604,
    "tag_zero_prunes": 2407,
    "memo_hits": 0,
    "memo_inserts": 0,
    "cycle_lookahead_rows": 19075819,
    "cycle_zero_prunes": 6435,
    "pair_checks": 29799832,
    "pair_removed": 1087048,
    "pair_zero_prunes": 51323,
    "pair_calls": 281798,
    "root_pair_checks": 726662,
    "root_pair_domains": 3078,
    "root_compatible_pairs": 726662,
    "root_pair_empty_tags": 0,
    "root_pair_unsupported_rows": 0,
    "root_pair_applied": 0,
    "root_pair_restored": 0,
    "joint_calls": 190763,
    "joint_nodes": 3101321,
    "joint_removed": 91810,
    "joint_zero_prunes": 313,
    "joint_budget": 0,
    "inherited_removed": 45918057,
    "inherited_restored": 45918057,
    "intersection_hits": 124054531,
    "joint_implication_hits": 78817901,
    "promoted_columns": 433471,
    "demoted_columns": 433471,
    "closure_rounds": 383500,
    "closure_zero_prunes": 85977,
    "midpoint_anchor0": 155,
    "midpoint_anchor1": 156,
    "initial_common_tags": 3078,
    "midpoint_zero_prunes": 0,
    "midpoint_hidden_rows": 0,
    "midpoint_scans": 0,
    "promoted_branch_nodes": 27,
    "pole_hall_calls": 280082,
    "pole_hall_prunes": 82369,
    "pole_hall_groups": 1461778,
    "degree_hall_calls": 72626,
    "degree_hall_prunes": 2362,
    "degree_hall_removed": 89029,
    "degree_hall_forced": 115069,
    "degree_hall_reserved": 620890,
    "degree_hall_replays": 0,
    "reservation_scans": 2389583,
    "reservation_removed": 1113138,
    "matching_forced": 340103,
    "matching_removed": 114582,
    "matching_replays": 0,
    "max_physical_edges": 42,
    "ordered_branch_nodes": 68598,
    "max_depth": 10,
    "seconds": 240.084,
    "row_ids": [],
    "tag_trial_log": [
      [
        14060,
        16384,
        "DEFERRED"
      ],
      [
        13422,
        6256,
        "EXHAUSTED"
      ],
      [
        14257,
        3089,
        "EXHAUSTED"
      ],
      [
        14697,
        4168,
        "EXHAUSTED"
      ],
      [
        15027,
        3908,
        "EXHAUSTED"
      ],
      [
        14150,
        16384,
        "DEFERRED"
      ],
      [
        13598,
        16384,
        "DEFERRED"
      ],
      [
        13656,
        16384,
        "DEFERRED"
      ],
      [
        13825,
        2048,
        "DEFERRED"
      ],
      [
        14545,
        1715,
        "EXHAUSTED"
      ],
      [
        13016,
        2048,
        "DEFERRED"
      ],
      [
        13084,
        2048,
        "DEFERRED"
      ],
      [
        14022,
        2048,
        "DEFERRED"
      ],
      [
        14290,
        2048,
        "DEFERRED"
      ],
      [
        13394,
        2048,
        "DEFERRED"
      ],
      [
        13570,
        2048,
        "DEFERRED"
      ],
      [
        14114,
        2048,
        "DEFERRED"
      ],
      [
        13804,
        2048,
        "DEFERRED"
      ],
      [
        13634,
        2048,
        "DEFERRED"
      ],
      [
        12721,
        1604,
        "EXHAUSTED"
      ],
      [
        12789,
        2048,
        "DEFERRED"
      ],
      [
        12365,
        713,
        "EXHAUSTED"
      ],
      [
        13269,
        2048,
        "DEFERRED"
      ],
      [
        15061,
        1444,
        "EXHAUSTED"
      ],
      [
        12961,
        2048,
        "DEFERRED"
      ],
      [
        13014,
        2048,
        "DEFERRED"
      ],
      [
        14993,
        2048,
        "DEFERRED"
      ],
      [
        12946,
        2048,
        "DEFERRED"
      ],
      [
        13116,
        2048,
        "DEFERRED"
      ],
      [
        14866,
        2048,
        "DEFERRED"
      ],
      [
        12510,
        2048,
        "DEFERRED"
      ],
      [
        14806,
        2048,
        "DEFERRED"
      ],
      [
        12862,
        2048,
        "DEFERRED"
      ],
      [
        13102,
        2048,
        "DEFERRED"
      ],
      [
        13204,
        2048,
        "DEFERRED"
      ],
      [
        13822,
        2048,
        "DEFERRED"
      ],
      [
        13552,
        2048,
        "DEFERRED"
      ],
      [
        13924,
        2048,
        "DEFERRED"
      ],
      [
        14272,
        2048,
        "DEFERRED"
      ],
      [
        12894,
        2048,
        "DEFERRED"
      ],
      [
        12463,
        2048,
        "DEFERRED"
      ],
      [
        12628,
        2048,
        "DEFERRED"
      ],
      [
        12996,
        2048,
        "DEFERRED"
      ],
      [
        14686,
        2048,
        "DEFERRED"
      ],
      [
        14848,
        2048,
        "DEFERRED"
      ],
      [
        14858,
        2048,
        "DEFERRED"
      ],
      [
        14480,
        2048,
        "DEFERRED"
      ],
      [
        15182,
        1749,
        "EXHAUSTED"
      ],
      [
        12563,
        1576,
        "EXHAUSTED"
      ],
      [
        12733,
        1306,
        "EXHAUSTED"
      ],
      [
        13850,
        2048,
        "DEFERRED"
      ],
      [
        13438,
        2048,
        "DEFERRED"
      ],
      [
        13540,
        2048,
        "DEFERRED"
      ],
      [
        14158,
        2048,
        "DEFERRED"
      ],
      [
        14260,
        2048,
        "DEFERRED"
      ],
      [
        14330,
        2048,
        "DEFERRED"
      ],
      [
        13130,
        2048,
        "DEFERRED"
      ],
      [
        13354,
        2048,
        "DEFERRED"
      ],
      [
        13456,
        2048,
        "DEFERRED"
      ],
      [
        14176,
        2048,
        "DEFERRED"
      ],
      [
        14462,
        2048,
        "DEFERRED"
      ],
      [
        13124,
        2048,
        "DEFERRED"
      ],
      [
        13736,
        2048,
        "DEFERRED"
      ],
      [
        13862,
        2048,
        "DEFERRED"
      ],
      [
        14078,
        2048,
        "DEFERRED"
      ],
      [
        14564,
        2048,
        "DEFERRED"
      ],
      [
        13358,
        2048,
        "DEFERRED"
      ],
      [
        13770,
        2048,
        "DEFERRED"
      ],
      [
        14180,
        2048,
        "DEFERRED"
      ],
      [
        13460,
        2048,
        "DEFERRED"
      ],
      [
        13914,
        2048,
        "DEFERRED"
      ],
      [
        14895,
        2048,
        "DEFERRED"
      ],
      [
        14671,
        934,
        "EXHAUSTED"
      ],
      [
        14997,
        2048,
        "DEFERRED"
      ],
      [
        13249,
        2048,
        "DEFERRED"
      ],
      [
        14225,
        2048,
        "DEFERRED"
      ],
      [
        14465,
        2048,
        "DEFERRED"
      ],
      [
        14773,
        1092,
        "EXHAUSTED"
      ],
      [
        12574,
        2048,
        "DEFERRED"
      ],
      [
        13147,
        2048,
        "DEFERRED"
      ],
      [
        13505,
        2048,
        "DEFERRED"
      ],
      [
        12676,
        2048,
        "DEFERRED"
      ],
      [
        13970,
        2048,
        "DEFERRED"
      ],
      [
        14434,
        2048,
        "DEFERRED"
      ],
      [
        14528,
        2048,
        "DEFERRED"
      ],
      [
        12778,
        2048,
        "DEFERRED"
      ],
      [
        12948,
        2048,
        "DEFERRED"
      ],
      [
        13336,
        2048,
        "DEFERRED"
      ],
      [
        13404,
        2048,
        "DEFERRED"
      ],
      [
        14124,
        2048,
        "DEFERRED"
      ],
      [
        15006,
        2048,
        "DEFERRED"
      ],
      [
        15173,
        2048,
        "DEFERRED"
      ],
      [
        13250,
        2048,
        "DEFERRED"
      ],
      [
        13714,
        2048,
        "DEFERRED"
      ],
      [
        13954,
        2048,
        "DEFERRED"
      ],
      [
        14800,
        2048,
        "DEFERRED"
      ],
      [
        12685,
        1117,
        "EXHAUSTED"
      ],
      [
        12903,
        1331,
        "EXHAUSTED"
      ],
      [
        13525,
        2048,
        "DEFERRED"
      ],
      [
        13743,
        1623,
        "EXHAUSTED"
      ],
      [
        14245,
        1354,
        "EXHAUSTED"
      ],
      [
        14537,
        2048,
        "DEFERRED"
      ],
      [
        14565,
        2048,
        "DEFERRED"
      ],
      [
        14743,
        1166,
        "EXHAUSTED"
      ],
      [
        13005,
        1446,
        "EXHAUSTED"
      ],
      [
        13845,
        2048,
        "DEFERRED"
      ],
      [
        14805,
        1812,
        "EXHAUSTED"
      ],
      [
        14857,
        2048,
        "DEFERRED"
      ],
      [
        14374,
        2048,
        "DEFERRED"
      ],
      [
        14485,
        1675,
        "EXHAUSTED"
      ],
      [
        14476,
        2048,
        "DEFERRED"
      ],
      [
        13206,
        2048,
        "DEFERRED"
      ],
      [
        14748,
        2048,
        "DEFERRED"
      ],
      [
        13085,
        2048,
        "DEFERRED"
      ],
      [
        14783,
        2048,
        "DEFERRED"
      ],
      [
        15047,
        2007,
        "EXHAUSTED"
      ],
      [
        12528,
        1450,
        "EXHAUSTED"
      ],
      [
        12579,
        1194,
        "EXHAUSTED"
      ],
      [
        13035,
        2048,
        "DEFERRED"
      ],
      [
        13943,
        2048,
        "DEFERRED"
      ],
      [
        13995,
        2048,
        "DEFERRED"
      ],
      [
        15147,
        1521,
        "EXHAUSTED"
      ],
      [
        12482,
        191,
        "BUDGET"
      ]
    ],
    "tag_edge_coverage": [
      [
        14060,
        42
      ],
      [
        13422,
        38
      ],
      [
        14257,
        38
      ],
      [
        14697,
        38
      ],
      [
        15027,
        37
      ],
      [
        14150,
        37
      ],
      [
        13598,
        37
      ],
      [
        13656,
        39
      ],
      [
        13825,
        35
      ],
      [
        14545,
        34
      ],
      [
        13016,
        35
      ],
      [
        13084,
        35
      ],
      [
        14022,
        34
      ],
      [
        14290,
        31
      ],
      [
        13394,
        35
      ],
      [
        13570,
        33
      ],
      [
        14114,
        34
      ],
      [
        13804,
        36
      ],
      [
        13634,
        37
      ],
      [
        12721,
        34
      ],
      [
        12789,
        33
      ],
      [
        12365,
        34
      ],
      [
        13269,
        37
      ],
      [
        15061,
        34
      ],
      [
        12961,
        36
      ],
      [
        13014,
        33
      ],
      [
        14993,
        33
      ],
      [
        12946,
        34
      ],
      [
        13116,
        33
      ],
      [
        14866,
        35
      ],
      [
        12510,
        33
      ],
      [
        14806,
        33
      ],
      [
        12862,
        33
      ],
      [
        13102,
        33
      ],
      [
        13204,
        35
      ],
      [
        13822,
        36
      ],
      [
        13552,
        34
      ],
      [
        13924,
        35
      ],
      [
        14272,
        34
      ],
      [
        12894,
        33
      ],
      [
        12463,
        34
      ],
      [
        12628,
        33
      ],
      [
        12996,
        33
      ],
      [
        14686,
        33
      ],
      [
        14848,
        33
      ],
      [
        14858,
        32
      ],
      [
        14480,
        36
      ],
      [
        15182,
        35
      ],
      [
        12563,
        32
      ],
      [
        12733,
        33
      ],
      [
        13850,
        34
      ],
      [
        13438,
        33
      ],
      [
        13540,
        33
      ],
      [
        14158,
        34
      ],
      [
        14260,
        33
      ],
      [
        14330,
        32
      ],
      [
        13130,
        34
      ],
      [
        13354,
        34
      ],
      [
        13456,
        36
      ],
      [
        14176,
        34
      ],
      [
        14462,
        35
      ],
      [
        13124,
        35
      ],
      [
        13736,
        38
      ],
      [
        13862,
        34
      ],
      [
        14078,
        32
      ],
      [
        14564,
        36
      ],
      [
        13358,
        33
      ],
      [
        13770,
        35
      ],
      [
        14180,
        33
      ],
      [
        13460,
        33
      ],
      [
        13914,
        35
      ],
      [
        14895,
        36
      ],
      [
        14671,
        33
      ],
      [
        14997,
        36
      ],
      [
        13249,
        36
      ],
      [
        14225,
        33
      ],
      [
        14465,
        35
      ],
      [
        14773,
        31
      ],
      [
        12574,
        32
      ],
      [
        13147,
        35
      ],
      [
        13505,
        34
      ],
      [
        12676,
        34
      ],
      [
        13970,
        33
      ],
      [
        14434,
        35
      ],
      [
        14528,
        35
      ],
      [
        12778,
        33
      ],
      [
        12948,
        32
      ],
      [
        13336,
        36
      ],
      [
        13404,
        32
      ],
      [
        14124,
        35
      ],
      [
        15006,
        34
      ],
      [
        15173,
        32
      ],
      [
        13250,
        34
      ],
      [
        13714,
        34
      ],
      [
        13954,
        38
      ],
      [
        14800,
        36
      ],
      [
        12685,
        34
      ],
      [
        12903,
        36
      ],
      [
        13525,
        36
      ],
      [
        13743,
        37
      ],
      [
        14245,
        36
      ],
      [
        14537,
        35
      ],
      [
        14565,
        38
      ],
      [
        14743,
        35
      ],
      [
        13005,
        33
      ],
      [
        13845,
        38
      ],
      [
        14805,
        37
      ],
      [
        14857,
        35
      ],
      [
        14374,
        33
      ],
      [
        14485,
        34
      ],
      [
        14476,
        34
      ],
      [
        13206,
        36
      ],
      [
        14748,
        35
      ],
      [
        13085,
        33
      ],
      [
        14783,
        39
      ],
      [
        15047,
        35
      ],
      [
        12528,
        32
      ],
      [
        12579,
        39
      ],
      [
        13035,
        36
      ],
      [
        13943,
        37
      ],
      [
        13995,
        34
      ],
      [
        15147,
        36
      ],
      [
        12482,
        30
      ]
    ]
  },
  "seconds": 244.483218573
}

Next: Compare high-coverage deep partitions and adaptive projection against generation78; if no cap, assess fresh geometry or a stronger exact residual model. BUDGET is not an exclusion.
