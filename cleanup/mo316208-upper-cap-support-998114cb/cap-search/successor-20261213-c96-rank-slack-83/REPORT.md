## C96 bounded positive-slack graphic-prefix support

Generation 82 completed run 49171058155, read all 272 preceding receipt files, passed 602 controls, and released at 4be83197948fc7116628a3bb3687e1a86392cc93. It visited 171898 nodes, removed 12888 unsupported rows, made 3094 tight-rank and 1354 local-rank prunes, visited 87 new partitions (13 diagnostic exhaustions), and reached 39/77 physical edges. Cumulative coverage is 1963/3078, 628 diagnostically exhausted. The present successor independently reconciles the full 274 actual historical receipt files and immutable catalogue/graph bytes before claim. For a row R in the next pairwise row-disjoint mandatory domain, let m be the sum of supported minimum edge counts in the preceding domains, r the contracted graphic rank of their relaxed union U, and g the rank gain of R after joining U. A feasible completion selecting R requires m+|R| <= rank(U union R)=r+g. Hence |R|-g > r-m excludes R, including positive slack. Keep the unfiltered union as an overestimate; taking the minimum of remaining supported rows can safely increase m for later prefixes. Apply this necessary condition for slack 0..2 and defer row deletions to reversible rollback. No independent external review or formal exclusion is claimed. The local deterministic exhaustive-prefix oracle and hosted replay check 91905 row assignments, including 10001 unsupported positive-slack rows and 442 lifted minima. Add 30 solver fixtures, retain the 240-second search and 2048-node slices, and prioritize previously unvisited midpoint tags. Exact graph, degree, midpoint and cycle constraints are unchanged.

{
  "C": 96,
  "shift": 20,
  "sink": 30,
  "core_id": 5,
  "mask": 0,
  "solver": "C96 factorized exact cover with bounded positive-slack graphic-prefix support",
  "source_sha256": "7aecb9ca4ca429cbf11bed8163c5b7a7cf5014c86b069e64f3b1b44d9b00e033",
  "exact_upper_verified": false,
  "cap_full_replay": false,
  "formal_exclusion": false,
  "full_problem_solved": false,
  "independent_external_review": false,
  "graph_sha256": "79e0edc355a3e6fa4620f8bf0df177566ef99397d55b6f0bfaf85d99b780b14b",
  "model_description_sha256": "d5f5af1b6425765ed809ae57706fa4b687bbdc8f9566953dcb3dcdbddd2a835e",
  "predecessor_model_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "predecessor_catalogue_sha256": "94002fcc2d9b5220be77deef6f5b71f5976da3bf4c7a04d8ce367a0705effe21",
  "predecessor_cpp_sha256": "6119dcfca90ebae06baec96f20adeb22f1f691c09a7fd064fe38c7d97e2403f5",
  "tag_slice_nodes": 2048,
  "degree_projection_min_physical_edges": 24,
  "domain_rank_min_physical_edges": 16,
  "domain_rank_max_groups": 16,
  "domain_rank_max_raw_domain": 16,
  "global_rank_enabled": false,
  "tag_order": "unvisited first then unfinished then diagnostic exhaustions, all retained",
  "tight_rank_contraction_support": true,
  "rank_slack_support_max": 2,
  "rank_slack_supported_minima": true,
  "prior_tag_outcomes": {
    "exhausted": 628,
    "deferred": 1322,
    "interrupted": 13,
    "unvisited": 1115
  },
  "root_pair_budget": 2000000,
  "pole_hall_max_raw_domain": 16,
  "pole_hall_max_groups": 16,
  "value_order": "unchanged generation76 scarcity and edge ordering",
  "matching_support": "Unchanged exact pole matching and reservation; secondary-column projection postponed until 24 physical edges on full catalogue. Tiny correctness controls keep projection enabled.",
  "audit_manifest_sha256": "53627927e3d48ddb4c924f183fea04d293a1619278f4eb984df27ceb94174cfc",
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
  "catalogue_seconds": 4.65478730300002,
  "cpp_source_sha256": "b160ce708999b2346ba06fd46a6edebb40a5e92de45dfc651d12a9ddc96fe3cb",
  "cpp_binary_sha256": "a66286c09c4fc1bc0a5e410233c39c4f4575e44247bb5ae56dfbc83218e6343c",
  "new_model_description_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "status": "BUDGET",
  "search": {
    "status": "BUDGET",
    "nodes": 182135,
    "row_trials": 182759,
    "cycle_rejects": 628,
    "filtered_column_evaluations": 25599526,
    "tag_zero_prunes": 2617,
    "memo_hits": 0,
    "memo_inserts": 0,
    "cycle_lookahead_rows": 10835347,
    "cycle_zero_prunes": 2481,
    "pair_checks": 17554161,
    "pair_removed": 638772,
    "pair_zero_prunes": 30110,
    "pair_calls": 166060,
    "root_pair_checks": 726662,
    "root_pair_domains": 3078,
    "root_compatible_pairs": 726662,
    "root_pair_empty_tags": 0,
    "root_pair_unsupported_rows": 0,
    "root_pair_applied": 0,
    "root_pair_restored": 0,
    "joint_calls": 112277,
    "joint_nodes": 1774353,
    "joint_removed": 52701,
    "joint_zero_prunes": 163,
    "joint_budget": 0,
    "inherited_removed": 27971910,
    "inherited_restored": 27971910,
    "intersection_hits": 74989155,
    "joint_implication_hits": 47639043,
    "promoted_columns": 242805,
    "demoted_columns": 242805,
    "closure_rounds": 224912,
    "closure_zero_prunes": 49649,
    "midpoint_anchor0": 155,
    "midpoint_anchor1": 156,
    "initial_common_tags": 3078,
    "midpoint_zero_prunes": 0,
    "midpoint_hidden_rows": 0,
    "midpoint_scans": 0,
    "promoted_branch_nodes": 9,
    "pole_hall_calls": 162094,
    "pole_hall_prunes": 47791,
    "pole_hall_groups": 795110,
    "degree_hall_calls": 39745,
    "degree_hall_prunes": 1078,
    "degree_hall_removed": 45693,
    "degree_hall_forced": 58690,
    "degree_hall_reserved": 336017,
    "degree_hall_replays": 0,
    "reservation_scans": 1335037,
    "reservation_removed": 626458,
    "matching_forced": 185653,
    "matching_removed": 60755,
    "matching_replays": 0,
    "slack_rank_enabled": 1,
    "slack_rank_checks": 90409,
    "slack_rank_removed": 21731,
    "slack_rank_positive_removed": 8035,
    "slack_rank_prunes": 4150,
    "slack_rank_min_lifts": 1553,
    "tight_rank_enabled": 1,
    "tight_rank_checks": 0,
    "tight_rank_removed": 0,
    "tight_rank_prunes": 0,
    "local_rank_enabled": 1,
    "local_rank_calls": 127064,
    "local_rank_prunes": 827,
    "local_rank_scans": 5198135,
    "rank_enabled": 0,
    "rank_calls": 0,
    "rank_prunes": 0,
    "rank_aborts": 0,
    "rank_scans": 0,
    "max_physical_edges": 40,
    "ordered_branch_nodes": 41979,
    "max_depth": 8,
    "seconds": 240.088,
    "row_ids": [],
    "tag_trial_log": [
      [
        13756,
        2048,
        "DEFERRED"
      ],
      [
        14886,
        2048,
        "DEFERRED"
      ],
      [
        13926,
        2048,
        "DEFERRED"
      ],
      [
        14988,
        2048,
        "DEFERRED"
      ],
      [
        13208,
        2048,
        "DEFERRED"
      ],
      [
        13928,
        2048,
        "DEFERRED"
      ],
      [
        14028,
        2048,
        "DEFERRED"
      ],
      [
        14440,
        2048,
        "DEFERRED"
      ],
      [
        13720,
        2048,
        "DEFERRED"
      ],
      [
        14608,
        2048,
        "DEFERRED"
      ],
      [
        12532,
        2048,
        "DEFERRED"
      ],
      [
        15118,
        2048,
        "DEFERRED"
      ],
      [
        12581,
        2048,
        "DEFERRED"
      ],
      [
        14549,
        2048,
        "DEFERRED"
      ],
      [
        14859,
        2048,
        "DEFERRED"
      ],
      [
        12681,
        2048,
        "DEFERRED"
      ],
      [
        13829,
        2048,
        "DEFERRED"
      ],
      [
        13059,
        2048,
        "DEFERRED"
      ],
      [
        13094,
        2048,
        "DEFERRED"
      ],
      [
        13196,
        2048,
        "DEFERRED"
      ],
      [
        14486,
        2048,
        "DEFERRED"
      ],
      [
        13098,
        2048,
        "DEFERRED"
      ],
      [
        13148,
        2048,
        "DEFERRED"
      ],
      [
        14054,
        2048,
        "DEFERRED"
      ],
      [
        14538,
        2048,
        "DEFERRED"
      ],
      [
        14586,
        2048,
        "DEFERRED"
      ],
      [
        14760,
        2048,
        "DEFERRED"
      ],
      [
        13200,
        2048,
        "DEFERRED"
      ],
      [
        13334,
        2048,
        "DEFERRED"
      ],
      [
        14328,
        2048,
        "DEFERRED"
      ],
      [
        13608,
        2048,
        "DEFERRED"
      ],
      [
        13728,
        2048,
        "DEFERRED"
      ],
      [
        13920,
        2048,
        "DEFERRED"
      ],
      [
        13285,
        2048,
        "DEFERRED"
      ],
      [
        13605,
        2048,
        "DEFERRED"
      ],
      [
        13009,
        2048,
        "DEFERRED"
      ],
      [
        14325,
        2048,
        "DEFERRED"
      ],
      [
        13745,
        2048,
        "DEFERRED"
      ],
      [
        13969,
        2048,
        "DEFERRED"
      ],
      [
        14005,
        2048,
        "DEFERRED"
      ],
      [
        14085,
        2048,
        "DEFERRED"
      ],
      [
        13765,
        2048,
        "DEFERRED"
      ],
      [
        13644,
        2048,
        "DEFERRED"
      ],
      [
        14364,
        2048,
        "DEFERRED"
      ],
      [
        14288,
        2048,
        "DEFERRED"
      ],
      [
        13974,
        2048,
        "DEFERRED"
      ],
      [
        12646,
        2048,
        "DEFERRED"
      ],
      [
        12748,
        2048,
        "DEFERRED"
      ],
      [
        14076,
        2048,
        "DEFERRED"
      ],
      [
        14566,
        2048,
        "DEFERRED"
      ],
      [
        13606,
        2048,
        "DEFERRED"
      ],
      [
        14248,
        2048,
        "DEFERRED"
      ],
      [
        14668,
        2048,
        "DEFERRED"
      ],
      [
        13528,
        2048,
        "DEFERRED"
      ],
      [
        13708,
        2048,
        "DEFERRED"
      ],
      [
        14120,
        2048,
        "DEFERRED"
      ],
      [
        13400,
        2048,
        "DEFERRED"
      ],
      [
        13684,
        2048,
        "DEFERRED"
      ],
      [
        14096,
        2048,
        "DEFERRED"
      ],
      [
        13376,
        2048,
        "DEFERRED"
      ],
      [
        13027,
        2048,
        "DEFERRED"
      ],
      [
        14723,
        2048,
        "DEFERRED"
      ],
      [
        13129,
        2048,
        "DEFERRED"
      ],
      [
        12803,
        2048,
        "DEFERRED"
      ],
      [
        13865,
        2048,
        "DEFERRED"
      ],
      [
        14551,
        1254,
        "EXHAUSTED"
      ],
      [
        14653,
        1794,
        "EXHAUSTED"
      ],
      [
        12905,
        2048,
        "DEFERRED"
      ],
      [
        13145,
        2048,
        "DEFERRED"
      ],
      [
        14314,
        2048,
        "DEFERRED"
      ],
      [
        13594,
        2048,
        "DEFERRED"
      ],
      [
        14484,
        2048,
        "DEFERRED"
      ],
      [
        13764,
        2048,
        "DEFERRED"
      ],
      [
        12757,
        2048,
        "DEFERRED"
      ],
      [
        14507,
        2048,
        "DEFERRED"
      ],
      [
        13103,
        2048,
        "DEFERRED"
      ],
      [
        13755,
        2048,
        "DEFERRED"
      ],
      [
        13805,
        2048,
        "DEFERRED"
      ],
      [
        14267,
        2048,
        "DEFERRED"
      ],
      [
        14543,
        2048,
        "DEFERRED"
      ],
      [
        13205,
        2048,
        "DEFERRED"
      ],
      [
        13243,
        2048,
        "DEFERRED"
      ],
      [
        14337,
        2048,
        "DEFERRED"
      ],
      [
        13547,
        2048,
        "DEFERRED"
      ],
      [
        13857,
        2048,
        "DEFERRED"
      ],
      [
        13617,
        2048,
        "DEFERRED"
      ],
      [
        12995,
        2048,
        "DEFERRED"
      ],
      [
        14365,
        1713,
        "EXHAUSTED"
      ],
      [
        14435,
        2048,
        "DEFERRED"
      ],
      [
        14869,
        1001,
        "EXHAUSTED"
      ],
      [
        12879,
        245,
        "BUDGET"
      ]
    ],
    "tag_edge_coverage": [
      [
        13756,
        34
      ],
      [
        14886,
        33
      ],
      [
        13926,
        35
      ],
      [
        14988,
        34
      ],
      [
        13208,
        33
      ],
      [
        13928,
        35
      ],
      [
        14028,
        36
      ],
      [
        14440,
        36
      ],
      [
        13720,
        35
      ],
      [
        14608,
        33
      ],
      [
        12532,
        32
      ],
      [
        15118,
        35
      ],
      [
        12581,
        33
      ],
      [
        14549,
        40
      ],
      [
        14859,
        36
      ],
      [
        12681,
        34
      ],
      [
        13829,
        36
      ],
      [
        13059,
        37
      ],
      [
        13094,
        33
      ],
      [
        13196,
        34
      ],
      [
        14486,
        34
      ],
      [
        13098,
        35
      ],
      [
        13148,
        35
      ],
      [
        14054,
        36
      ],
      [
        14538,
        36
      ],
      [
        14586,
        34
      ],
      [
        14760,
        35
      ],
      [
        13200,
        36
      ],
      [
        13334,
        38
      ],
      [
        14328,
        36
      ],
      [
        13608,
        34
      ],
      [
        13728,
        38
      ],
      [
        13920,
        34
      ],
      [
        13285,
        36
      ],
      [
        13605,
        34
      ],
      [
        13009,
        34
      ],
      [
        14325,
        38
      ],
      [
        13745,
        35
      ],
      [
        13969,
        33
      ],
      [
        14005,
        37
      ],
      [
        14085,
        35
      ],
      [
        13765,
        36
      ],
      [
        13644,
        34
      ],
      [
        14364,
        35
      ],
      [
        14288,
        36
      ],
      [
        13974,
        33
      ],
      [
        12646,
        39
      ],
      [
        12748,
        35
      ],
      [
        14076,
        34
      ],
      [
        14566,
        35
      ],
      [
        13606,
        36
      ],
      [
        14248,
        32
      ],
      [
        14668,
        34
      ],
      [
        13528,
        34
      ],
      [
        13708,
        35
      ],
      [
        14120,
        36
      ],
      [
        13400,
        33
      ],
      [
        13684,
        36
      ],
      [
        14096,
        39
      ],
      [
        13376,
        35
      ],
      [
        13027,
        34
      ],
      [
        14723,
        34
      ],
      [
        13129,
        38
      ],
      [
        12803,
        33
      ],
      [
        13865,
        34
      ],
      [
        14551,
        32
      ],
      [
        14653,
        35
      ],
      [
        12905,
        35
      ],
      [
        13145,
        35
      ],
      [
        14314,
        33
      ],
      [
        13594,
        37
      ],
      [
        14484,
        33
      ],
      [
        13764,
        36
      ],
      [
        12757,
        35
      ],
      [
        14507,
        36
      ],
      [
        13103,
        36
      ],
      [
        13755,
        37
      ],
      [
        13805,
        34
      ],
      [
        14267,
        36
      ],
      [
        14543,
        36
      ],
      [
        13205,
        35
      ],
      [
        13243,
        31
      ],
      [
        14337,
        35
      ],
      [
        13547,
        36
      ],
      [
        13857,
        36
      ],
      [
        13617,
        34
      ],
      [
        12995,
        34
      ],
      [
        14365,
        36
      ],
      [
        14435,
        34
      ],
      [
        14869,
        34
      ],
      [
        12879,
        32
      ]
    ]
  },
  "seconds": 246.40981346300003
}

Next: Measure positive-slack support and lifted-minimum deductions, coverage and throughput; prioritize fresh geometry if the current fixed C96 lane remains low-coverage. BUDGET is not an exclusion.
