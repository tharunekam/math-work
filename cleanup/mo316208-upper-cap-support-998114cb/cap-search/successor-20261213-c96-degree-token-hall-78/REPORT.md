## C96 exact secondary-column projection matching

Generation 77 reconciled 262 historical receipts, visited 145 new midpoint tags, made 1,000,272 pole reservation deletions and reached 40 of 77 physical edges. Cumulative 1467/3078 tags, including 543 diagnostic exhaustions. All 264 actual historical receipt bytes and frozen source/catalogue hashes are checked before claim or candidate search. For each selected pairwise row-disjoint mandatory domain, choose a deterministic exclusive column of each live row other than its anchor and last-column pole token; omit domains having any row with no such representative. Every physical cover selects distinct rows from these domains, and their representative columns must be distinct. Hall deficiency, unsupported matching edges and forced representatives thus give sound necessary conditions. A forced representative cannot be occupied by a row that does not project to that representative in one of the selected domains. Bounded scan omissions lose deductions only. All old controls plus 30 new full-cover oracle fixtures are required; tiny projected matchings are independently enumerated. Retain 2048-node slices and 240s budget, favoring unvisited tags. No external independent review; diagnostic outcomes are not formal exclusions.

{
  "C": 96,
  "shift": 20,
  "sink": 30,
  "core_id": 5,
  "mask": 0,
  "solver": "C96 factorized exact cover with secondary-column projection matching support",
  "source_sha256": "64f340e579a574bb6786ba4bcf1bf3350995d47c7f4a0cba89a9c6685dc08e46",
  "exact_upper_verified": false,
  "cap_full_replay": false,
  "formal_exclusion": false,
  "full_problem_solved": false,
  "independent_external_review": false,
  "graph_sha256": "79e0edc355a3e6fa4620f8bf0df177566ef99397d55b6f0bfaf85d99b780b14b",
  "model_description_sha256": "d5f5af1b6425765ed809ae57706fa4b687bbdc8f9566953dcb3dcdbddd2a835e",
  "predecessor_model_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "predecessor_catalogue_sha256": "94002fcc2d9b5220be77deef6f5b71f5976da3bf4c7a04d8ce367a0705effe21",
  "predecessor_cpp_sha256": "c6593b41b6f554302dcdc667bb04cae991ebca6c5dbacdea05c100ecd6aecca5",
  "tag_slice_nodes": 2048,
  "tag_order": "unvisited then unfinished then diagnostically exhausted; all retained",
  "prior_tag_outcomes": {
    "exhausted": 543,
    "deferred": 916,
    "interrupted": 8,
    "unvisited": 1611
  },
  "root_pair_budget": 2000000,
  "pole_hall_max_raw_domain": 16,
  "pole_hall_max_groups": 16,
  "value_order": "unchanged generation76 scarcity and edge ordering",
  "matching_support": "Previous pole matching plus a second exclusive column per row selected deterministically outside anchor and last column; omit domains with missing projection; exact matching edge support and mandatory representative reservation with 128-column and 256-node-scan caps",
  "audit_manifest_sha256": "881a79f63bce91bf54f5cfda5393892583cbf26f6b48e9c8566e8b6b0fb353d6",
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
  "catalogue_seconds": 5.588114182000027,
  "cpp_source_sha256": "3e8ff0c410e4fefc0c49c1c22d5d255effaf2c0ddab0f871ecd21ff8cb376bab",
  "cpp_binary_sha256": "257758fd7838c452ce69483838fee1afbad8766f5c31d3dd7db2c04e9751bd5b",
  "new_model_description_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "status": "BUDGET",
  "search": {
    "status": "BUDGET",
    "nodes": 162820,
    "row_trials": 163339,
    "cycle_rejects": 535,
    "filtered_column_evaluations": 23959482,
    "tag_zero_prunes": 1670,
    "memo_hits": 0,
    "memo_inserts": 0,
    "cycle_lookahead_rows": 10558304,
    "cycle_zero_prunes": 3421,
    "pair_checks": 16554102,
    "pair_removed": 549359,
    "pair_zero_prunes": 25095,
    "pair_calls": 154557,
    "root_pair_checks": 726662,
    "root_pair_domains": 3078,
    "root_compatible_pairs": 726662,
    "root_pair_empty_tags": 0,
    "root_pair_unsupported_rows": 0,
    "root_pair_applied": 0,
    "root_pair_restored": 0,
    "joint_calls": 108277,
    "joint_nodes": 1732003,
    "joint_removed": 52041,
    "joint_zero_prunes": 154,
    "joint_budget": 0,
    "inherited_removed": 25029617,
    "inherited_restored": 25029617,
    "intersection_hits": 67963353,
    "joint_implication_hits": 41681442,
    "promoted_columns": 229982,
    "demoted_columns": 229982,
    "closure_rounds": 212360,
    "closure_zero_prunes": 46870,
    "midpoint_anchor0": 155,
    "midpoint_anchor1": 156,
    "initial_common_tags": 3078,
    "midpoint_zero_prunes": 0,
    "midpoint_hidden_rows": 0,
    "midpoint_scans": 0,
    "promoted_branch_nodes": 14,
    "pole_hall_calls": 150095,
    "pole_hall_prunes": 40743,
    "pole_hall_groups": 797932,
    "degree_hall_calls": 109352,
    "degree_hall_prunes": 1748,
    "degree_hall_removed": 87068,
    "degree_hall_forced": 104044,
    "degree_hall_reserved": 679233,
    "degree_hall_replays": 0,
    "reservation_scans": 1205791,
    "reservation_removed": 552348,
    "matching_forced": 180852,
    "matching_removed": 57411,
    "matching_replays": 0,
    "max_physical_edges": 42,
    "ordered_branch_nodes": 39461,
    "max_depth": 9,
    "seconds": 240.091,
    "row_ids": [],
    "tag_trial_log": [
      [
        15239,
        1218,
        "EXHAUSTED"
      ],
      [
        12639,
        533,
        "EXHAUSTED"
      ],
      [
        12937,
        2048,
        "DEFERRED"
      ],
      [
        12641,
        1380,
        "EXHAUSTED"
      ],
      [
        12694,
        2048,
        "DEFERRED"
      ],
      [
        13150,
        2048,
        "DEFERRED"
      ],
      [
        14617,
        2048,
        "DEFERRED"
      ],
      [
        12626,
        2048,
        "DEFERRED"
      ],
      [
        12796,
        2048,
        "DEFERRED"
      ],
      [
        13182,
        2048,
        "DEFERRED"
      ],
      [
        13470,
        2048,
        "DEFERRED"
      ],
      [
        13577,
        2048,
        "DEFERRED"
      ],
      [
        13897,
        2048,
        "DEFERRED"
      ],
      [
        14190,
        2048,
        "DEFERRED"
      ],
      [
        14546,
        2048,
        "DEFERRED"
      ],
      [
        13870,
        2048,
        "DEFERRED"
      ],
      [
        14297,
        1810,
        "EXHAUSTED"
      ],
      [
        15125,
        2048,
        "DEFERRED"
      ],
      [
        12828,
        2048,
        "DEFERRED"
      ],
      [
        13422,
        2048,
        "DEFERRED"
      ],
      [
        13952,
        2048,
        "DEFERRED"
      ],
      [
        14142,
        2048,
        "DEFERRED"
      ],
      [
        13322,
        2048,
        "DEFERRED"
      ],
      [
        13524,
        2048,
        "DEFERRED"
      ],
      [
        13642,
        2048,
        "DEFERRED"
      ],
      [
        14042,
        2048,
        "DEFERRED"
      ],
      [
        14244,
        2048,
        "DEFERRED"
      ],
      [
        14362,
        2048,
        "DEFERRED"
      ],
      [
        13232,
        2048,
        "DEFERRED"
      ],
      [
        13115,
        1905,
        "EXHAUSTED"
      ],
      [
        13195,
        2048,
        "DEFERRED"
      ],
      [
        13435,
        1732,
        "EXHAUSTED"
      ],
      [
        14155,
        1536,
        "EXHAUSTED"
      ],
      [
        12743,
        1423,
        "EXHAUSTED"
      ],
      [
        13835,
        1621,
        "EXHAUSTED"
      ],
      [
        14737,
        2048,
        "DEFERRED"
      ],
      [
        14903,
        1559,
        "EXHAUSTED"
      ],
      [
        15027,
        2048,
        "DEFERRED"
      ],
      [
        12845,
        2048,
        "DEFERRED"
      ],
      [
        13217,
        2048,
        "DEFERRED"
      ],
      [
        13537,
        2048,
        "DEFERRED"
      ],
      [
        14257,
        2048,
        "DEFERRED"
      ],
      [
        14417,
        2048,
        "DEFERRED"
      ],
      [
        14697,
        2048,
        "DEFERRED"
      ],
      [
        14975,
        2048,
        "DEFERRED"
      ],
      [
        15077,
        2048,
        "DEFERRED"
      ],
      [
        12671,
        1687,
        "EXHAUSTED"
      ],
      [
        12723,
        2048,
        "DEFERRED"
      ],
      [
        12897,
        2048,
        "DEFERRED"
      ],
      [
        13937,
        2048,
        "DEFERRED"
      ],
      [
        14865,
        2048,
        "DEFERRED"
      ],
      [
        15009,
        2048,
        "DEFERRED"
      ],
      [
        12773,
        2048,
        "DEFERRED"
      ],
      [
        12893,
        2048,
        "DEFERRED"
      ],
      [
        13142,
        2048,
        "DEFERRED"
      ],
      [
        14693,
        2048,
        "DEFERRED"
      ],
      [
        14150,
        2048,
        "DEFERRED"
      ],
      [
        13074,
        2048,
        "DEFERRED"
      ],
      [
        13194,
        2048,
        "DEFERRED"
      ],
      [
        13430,
        2048,
        "DEFERRED"
      ],
      [
        14010,
        2048,
        "DEFERRED"
      ],
      [
        14318,
        2048,
        "DEFERRED"
      ],
      [
        14420,
        2048,
        "DEFERRED"
      ],
      [
        13290,
        2048,
        "DEFERRED"
      ],
      [
        13296,
        2048,
        "DEFERRED"
      ],
      [
        13598,
        2048,
        "DEFERRED"
      ],
      [
        13656,
        2048,
        "DEFERRED"
      ],
      [
        13700,
        2048,
        "DEFERRED"
      ],
      [
        13958,
        2048,
        "DEFERRED"
      ],
      [
        14060,
        2048,
        "DEFERRED"
      ],
      [
        14370,
        2048,
        "DEFERRED"
      ],
      [
        14376,
        2048,
        "DEFERRED"
      ],
      [
        14514,
        2048,
        "DEFERRED"
      ],
      [
        14490,
        2048,
        "DEFERRED"
      ],
      [
        13238,
        2048,
        "DEFERRED"
      ],
      [
        13340,
        2048,
        "DEFERRED"
      ],
      [
        13650,
        2048,
        "DEFERRED"
      ],
      [
        14016,
        2048,
        "DEFERRED"
      ],
      [
        14575,
        1466,
        "EXHAUSTED"
      ],
      [
        14991,
        653,
        "EXHAUSTED"
      ],
      [
        12929,
        2048,
        "DEFERRED"
      ],
      [
        14677,
        1481,
        "EXHAUSTED"
      ],
      [
        15093,
        978,
        "EXHAUSTED"
      ],
      [
        12827,
        1034,
        "EXHAUSTED"
      ],
      [
        14785,
        1540,
        "BUDGET"
      ]
    ],
    "tag_edge_coverage": [
      [
        15239,
        32
      ],
      [
        12639,
        30
      ],
      [
        12937,
        34
      ],
      [
        12641,
        36
      ],
      [
        12694,
        34
      ],
      [
        13150,
        35
      ],
      [
        14617,
        35
      ],
      [
        12626,
        33
      ],
      [
        12796,
        30
      ],
      [
        13182,
        34
      ],
      [
        13470,
        33
      ],
      [
        13577,
        33
      ],
      [
        13897,
        34
      ],
      [
        14190,
        34
      ],
      [
        14546,
        33
      ],
      [
        13870,
        33
      ],
      [
        14297,
        35
      ],
      [
        15125,
        35
      ],
      [
        12828,
        35
      ],
      [
        13422,
        38
      ],
      [
        13952,
        34
      ],
      [
        14142,
        34
      ],
      [
        13322,
        32
      ],
      [
        13524,
        34
      ],
      [
        13642,
        32
      ],
      [
        14042,
        33
      ],
      [
        14244,
        36
      ],
      [
        14362,
        34
      ],
      [
        13232,
        33
      ],
      [
        13115,
        34
      ],
      [
        13195,
        34
      ],
      [
        13435,
        35
      ],
      [
        14155,
        35
      ],
      [
        12743,
        34
      ],
      [
        13835,
        33
      ],
      [
        14737,
        35
      ],
      [
        14903,
        35
      ],
      [
        15027,
        37
      ],
      [
        12845,
        33
      ],
      [
        13217,
        36
      ],
      [
        13537,
        35
      ],
      [
        14257,
        38
      ],
      [
        14417,
        33
      ],
      [
        14697,
        38
      ],
      [
        14975,
        33
      ],
      [
        15077,
        36
      ],
      [
        12671,
        32
      ],
      [
        12723,
        32
      ],
      [
        12897,
        34
      ],
      [
        13937,
        35
      ],
      [
        14865,
        35
      ],
      [
        15009,
        35
      ],
      [
        12773,
        33
      ],
      [
        12893,
        34
      ],
      [
        13142,
        36
      ],
      [
        14693,
        33
      ],
      [
        14150,
        37
      ],
      [
        13074,
        32
      ],
      [
        13194,
        36
      ],
      [
        13430,
        35
      ],
      [
        14010,
        34
      ],
      [
        14318,
        35
      ],
      [
        14420,
        35
      ],
      [
        13290,
        35
      ],
      [
        13296,
        34
      ],
      [
        13598,
        37
      ],
      [
        13656,
        37
      ],
      [
        13700,
        35
      ],
      [
        13958,
        34
      ],
      [
        14060,
        42
      ],
      [
        14370,
        33
      ],
      [
        14376,
        35
      ],
      [
        14514,
        32
      ],
      [
        14490,
        34
      ],
      [
        13238,
        35
      ],
      [
        13340,
        36
      ],
      [
        13650,
        36
      ],
      [
        14016,
        34
      ],
      [
        14575,
        34
      ],
      [
        14991,
        30
      ],
      [
        12929,
        34
      ],
      [
        14677,
        33
      ],
      [
        15093,
        31
      ],
      [
        12827,
        34
      ],
      [
        14785,
        35
      ]
    ]
  },
  "seconds": 247.61875031599993
}

Next: Measure the independent degree projection matching prunes and coverage; if low yield, change exact geometry or deeper branching; BUDGET is not an exclusion.
