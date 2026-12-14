## C96 supported-only graphic-prefix union

Generation 83 released at ab85bcda6816e56319cc4d4789720d1f49af5efd after successful run 49177697992: 182135 nodes, 21731 slack-rank removals (8035 positive-slack), 4150 slack-rank prunes, 1553 lifted minima, 40/77 physical edges. 91 new midpoint tags, including four diagnostic exhaustions; cumulative 2054/3078 visited, 632 diagnostic exhaustions. Both exact receipts agree. Reconcile all 276 actual historical receipts before claim. For disjoint mandatory domains, each earlier supported domain union contains every edge used by any feasible completion. The prefix minimum m lower-bounds their total selected edges. For a row R, m+|R| > rank(U union R) excludes R; consequently its edges may be omitted from U for subsequent domains. Induction preserves all feasible completions. The supported union has no larger graphic rank than the original relaxed union; tightening can expose additional obstructions. The code skips only rows rejected within the current domain, uses deferred reversible removals, and preserves the supported minimum and exact degree, tag and cycle constraints. Independent local exhaustive oracle checked 29974 rows, 11150 unsupported rows and 1103 strict rank shrink events; hosted replay and 30 extra solver controls required. Keep slack bound 0..2 and 240-second budget, prioritize unvisited tags. No external independent review or formal exclusion is claimed.

{
  "C": 96,
  "shift": 20,
  "sink": 30,
  "core_id": 5,
  "mask": 0,
  "solver": "C96 factorized exact cover with supported-row graphic-prefix union",
  "source_sha256": "d9425f1f80b65648d947e0a0f43101d148dbddc360a1c353673088753b0c4492",
  "exact_upper_verified": false,
  "cap_full_replay": false,
  "formal_exclusion": false,
  "full_problem_solved": false,
  "independent_external_review": false,
  "graph_sha256": "79e0edc355a3e6fa4620f8bf0df177566ef99397d55b6f0bfaf85d99b780b14b",
  "model_description_sha256": "d5f5af1b6425765ed809ae57706fa4b687bbdc8f9566953dcb3dcdbddd2a835e",
  "predecessor_model_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "predecessor_catalogue_sha256": "94002fcc2d9b5220be77deef6f5b71f5976da3bf4c7a04d8ce367a0705effe21",
  "predecessor_cpp_sha256": "b160ce708999b2346ba06fd46a6edebb40a5e92de45dfc651d12a9ddc96fe3cb",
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
  "supported_only_prefix_union": true,
  "prior_tag_outcomes": {
    "exhausted": 632,
    "deferred": 1408,
    "interrupted": 14,
    "unvisited": 1024
  },
  "root_pair_budget": 2000000,
  "pole_hall_max_raw_domain": 16,
  "pole_hall_max_groups": 16,
  "value_order": "unchanged generation76 scarcity and edge ordering",
  "matching_support": "Unchanged exact pole matching and reservation; secondary-column projection postponed until 24 physical edges on full catalogue. Tiny correctness controls keep projection enabled.",
  "audit_manifest_sha256": "781a98de6bac508f300f396cce2ccf540c6e345e85b6247d763702204d64693f",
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
  "catalogue_seconds": 4.090752800000018,
  "cpp_source_sha256": "aa399cb616d2c97b1e0431102155541029daac12d01781ce6479215a1342efc3",
  "cpp_binary_sha256": "ed81ab6a73e7d75d2aa0dadde5f0ad7bea7a61b6cbe7f2e231e370d3ac388e03",
  "new_model_description_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "status": "BUDGET",
  "search": {
    "status": "BUDGET",
    "nodes": 200251,
    "row_trials": 200849,
    "cycle_rejects": 603,
    "filtered_column_evaluations": 28933689,
    "tag_zero_prunes": 2516,
    "memo_hits": 0,
    "memo_inserts": 0,
    "cycle_lookahead_rows": 12653106,
    "cycle_zero_prunes": 2595,
    "pair_checks": 19820870,
    "pair_removed": 714369,
    "pair_zero_prunes": 33843,
    "pair_calls": 188755,
    "root_pair_checks": 726662,
    "root_pair_domains": 3078,
    "root_compatible_pairs": 726662,
    "root_pair_empty_tags": 0,
    "root_pair_unsupported_rows": 0,
    "root_pair_applied": 0,
    "root_pair_restored": 0,
    "joint_calls": 129088,
    "joint_nodes": 2074704,
    "joint_removed": 60698,
    "joint_zero_prunes": 204,
    "joint_budget": 0,
    "inherited_removed": 31044580,
    "inherited_restored": 31044580,
    "intersection_hits": 83251912,
    "joint_implication_hits": 52920987,
    "promoted_columns": 271719,
    "demoted_columns": 271719,
    "closure_rounds": 254174,
    "closure_zero_prunes": 56619,
    "midpoint_anchor0": 155,
    "midpoint_anchor1": 156,
    "initial_common_tags": 3078,
    "midpoint_zero_prunes": 0,
    "midpoint_hidden_rows": 0,
    "midpoint_scans": 0,
    "promoted_branch_nodes": 12,
    "pole_hall_calls": 178859,
    "pole_hall_prunes": 49574,
    "pole_hall_groups": 899601,
    "degree_hall_calls": 43904,
    "degree_hall_prunes": 1081,
    "degree_hall_removed": 50060,
    "degree_hall_forced": 64552,
    "degree_hall_reserved": 353363,
    "degree_hall_replays": 0,
    "reservation_scans": 1452742,
    "reservation_removed": 674396,
    "matching_forced": 205391,
    "matching_removed": 68006,
    "matching_replays": 0,
    "filtered_rank_enabled": 1,
    "filtered_union_rows_skipped": 12369,
    "slack_rank_enabled": 1,
    "slack_rank_checks": 102921,
    "slack_rank_removed": 26265,
    "slack_rank_positive_removed": 8523,
    "slack_rank_prunes": 4713,
    "slack_rank_min_lifts": 1933,
    "tight_rank_enabled": 1,
    "tight_rank_checks": 0,
    "tight_rank_removed": 0,
    "tight_rank_prunes": 0,
    "local_rank_enabled": 1,
    "local_rank_calls": 143126,
    "local_rank_prunes": 1004,
    "local_rank_scans": 5862909,
    "rank_enabled": 0,
    "rank_calls": 0,
    "rank_prunes": 0,
    "rank_aborts": 0,
    "rank_scans": 0,
    "max_physical_edges": 38,
    "ordered_branch_nodes": 47129,
    "max_depth": 9,
    "seconds": 240.236,
    "row_ids": [],
    "tag_trial_log": [
      [
        13315,
        2048,
        "DEFERRED"
      ],
      [
        14755,
        2048,
        "DEFERRED"
      ],
      [
        15139,
        2048,
        "DEFERRED"
      ],
      [
        14081,
        2048,
        "DEFERRED"
      ],
      [
        14134,
        2048,
        "DEFERRED"
      ],
      [
        13361,
        2048,
        "DEFERRED"
      ],
      [
        13414,
        2048,
        "DEFERRED"
      ],
      [
        14236,
        2048,
        "DEFERRED"
      ],
      [
        13106,
        2048,
        "DEFERRED"
      ],
      [
        13516,
        2048,
        "DEFERRED"
      ],
      [
        13826,
        2048,
        "DEFERRED"
      ],
      [
        14338,
        2048,
        "DEFERRED"
      ],
      [
        14680,
        2048,
        "DEFERRED"
      ],
      [
        13240,
        2048,
        "DEFERRED"
      ],
      [
        13618,
        2048,
        "DEFERRED"
      ],
      [
        12399,
        2048,
        "DEFERRED"
      ],
      [
        12797,
        2048,
        "DEFERRED"
      ],
      [
        13983,
        2048,
        "DEFERRED"
      ],
      [
        14855,
        2048,
        "DEFERRED"
      ],
      [
        15011,
        2048,
        "DEFERRED"
      ],
      [
        12841,
        2048,
        "DEFERRED"
      ],
      [
        12849,
        2048,
        "DEFERRED"
      ],
      [
        13219,
        2048,
        "DEFERRED"
      ],
      [
        13663,
        2048,
        "DEFERRED"
      ],
      [
        14957,
        2048,
        "DEFERRED"
      ],
      [
        13031,
        2048,
        "DEFERRED"
      ],
      [
        13905,
        2048,
        "DEFERRED"
      ],
      [
        13133,
        2048,
        "DEFERRED"
      ],
      [
        13809,
        2048,
        "DEFERRED"
      ],
      [
        14169,
        2048,
        "DEFERRED"
      ],
      [
        14265,
        2048,
        "DEFERRED"
      ],
      [
        13449,
        2048,
        "DEFERRED"
      ],
      [
        13545,
        2048,
        "DEFERRED"
      ],
      [
        14378,
        2048,
        "DEFERRED"
      ],
      [
        14505,
        2048,
        "DEFERRED"
      ],
      [
        14746,
        2048,
        "DEFERRED"
      ],
      [
        12938,
        2048,
        "DEFERRED"
      ],
      [
        13484,
        2048,
        "DEFERRED"
      ],
      [
        13040,
        2048,
        "DEFERRED"
      ],
      [
        13760,
        2048,
        "DEFERRED"
      ],
      [
        13888,
        2048,
        "DEFERRED"
      ],
      [
        14204,
        2048,
        "DEFERRED"
      ],
      [
        12707,
        1545,
        "EXHAUSTED"
      ],
      [
        12809,
        2048,
        "DEFERRED"
      ],
      [
        14871,
        1301,
        "EXHAUSTED"
      ],
      [
        14973,
        2048,
        "DEFERRED"
      ],
      [
        15043,
        1721,
        "EXHAUSTED"
      ],
      [
        13123,
        2048,
        "DEFERRED"
      ],
      [
        13465,
        2048,
        "DEFERRED"
      ],
      [
        14185,
        2048,
        "DEFERRED"
      ],
      [
        13225,
        2048,
        "DEFERRED"
      ],
      [
        13274,
        2048,
        "DEFERRED"
      ],
      [
        13994,
        2048,
        "DEFERRED"
      ],
      [
        13444,
        2048,
        "DEFERRED"
      ],
      [
        14164,
        2048,
        "DEFERRED"
      ],
      [
        12806,
        2048,
        "DEFERRED"
      ],
      [
        12908,
        2048,
        "DEFERRED"
      ],
      [
        13814,
        2048,
        "DEFERRED"
      ],
      [
        14726,
        2048,
        "DEFERRED"
      ],
      [
        13766,
        2048,
        "DEFERRED"
      ],
      [
        13916,
        2048,
        "DEFERRED"
      ],
      [
        13968,
        2048,
        "DEFERRED"
      ],
      [
        14828,
        2048,
        "DEFERRED"
      ],
      [
        12858,
        2048,
        "DEFERRED"
      ],
      [
        13248,
        2048,
        "DEFERRED"
      ],
      [
        13868,
        2048,
        "DEFERRED"
      ],
      [
        14088,
        2048,
        "DEFERRED"
      ],
      [
        14280,
        2048,
        "DEFERRED"
      ],
      [
        14778,
        2048,
        "DEFERRED"
      ],
      [
        13368,
        2048,
        "DEFERRED"
      ],
      [
        13560,
        2048,
        "DEFERRED"
      ],
      [
        13167,
        2048,
        "DEFERRED"
      ],
      [
        15184,
        2048,
        "DEFERRED"
      ],
      [
        12559,
        848,
        "EXHAUSTED"
      ],
      [
        14401,
        2048,
        "DEFERRED"
      ],
      [
        14454,
        2048,
        "DEFERRED"
      ],
      [
        14821,
        1789,
        "EXHAUSTED"
      ],
      [
        13681,
        2048,
        "DEFERRED"
      ],
      [
        13734,
        2048,
        "DEFERRED"
      ],
      [
        14146,
        2048,
        "DEFERRED"
      ],
      [
        14556,
        2048,
        "DEFERRED"
      ],
      [
        13426,
        2048,
        "DEFERRED"
      ],
      [
        13836,
        2048,
        "DEFERRED"
      ],
      [
        14018,
        2048,
        "DEFERRED"
      ],
      [
        14360,
        2048,
        "DEFERRED"
      ],
      [
        12920,
        2048,
        "DEFERRED"
      ],
      [
        13298,
        2048,
        "DEFERRED"
      ],
      [
        12691,
        2048,
        "DEFERRED"
      ],
      [
        12522,
        2048,
        "DEFERRED"
      ],
      [
        12899,
        2048,
        "DEFERRED"
      ],
      [
        13077,
        2048,
        "DEFERRED"
      ],
      [
        13395,
        2048,
        "DEFERRED"
      ],
      [
        13703,
        2048,
        "DEFERRED"
      ],
      [
        14115,
        2048,
        "DEFERRED"
      ],
      [
        14827,
        2048,
        "DEFERRED"
      ],
      [
        13445,
        2048,
        "DEFERRED"
      ],
      [
        13875,
        2048,
        "DEFERRED"
      ],
      [
        13977,
        2048,
        "DEFERRED"
      ],
      [
        14165,
        2048,
        "DEFERRED"
      ],
      [
        14587,
        535,
        "BUDGET"
      ]
    ],
    "tag_edge_coverage": [
      [
        13315,
        35
      ],
      [
        14755,
        36
      ],
      [
        15139,
        33
      ],
      [
        14081,
        33
      ],
      [
        14134,
        35
      ],
      [
        13361,
        38
      ],
      [
        13414,
        33
      ],
      [
        14236,
        34
      ],
      [
        13106,
        33
      ],
      [
        13516,
        33
      ],
      [
        13826,
        33
      ],
      [
        14338,
        34
      ],
      [
        14680,
        35
      ],
      [
        13240,
        34
      ],
      [
        13618,
        35
      ],
      [
        12399,
        35
      ],
      [
        12797,
        34
      ],
      [
        13983,
        36
      ],
      [
        14855,
        36
      ],
      [
        15011,
        33
      ],
      [
        12841,
        34
      ],
      [
        12849,
        34
      ],
      [
        13219,
        36
      ],
      [
        13663,
        35
      ],
      [
        14957,
        35
      ],
      [
        13031,
        34
      ],
      [
        13905,
        35
      ],
      [
        13133,
        34
      ],
      [
        13809,
        37
      ],
      [
        14169,
        34
      ],
      [
        14265,
        35
      ],
      [
        13449,
        34
      ],
      [
        13545,
        36
      ],
      [
        14378,
        32
      ],
      [
        14505,
        32
      ],
      [
        14746,
        32
      ],
      [
        12938,
        35
      ],
      [
        13484,
        36
      ],
      [
        13040,
        34
      ],
      [
        13760,
        33
      ],
      [
        13888,
        35
      ],
      [
        14204,
        34
      ],
      [
        12707,
        31
      ],
      [
        12809,
        32
      ],
      [
        14871,
        31
      ],
      [
        14973,
        31
      ],
      [
        15043,
        32
      ],
      [
        13123,
        33
      ],
      [
        13465,
        35
      ],
      [
        14185,
        36
      ],
      [
        13225,
        37
      ],
      [
        13274,
        34
      ],
      [
        13994,
        35
      ],
      [
        13444,
        36
      ],
      [
        14164,
        35
      ],
      [
        12806,
        33
      ],
      [
        12908,
        33
      ],
      [
        13814,
        34
      ],
      [
        14726,
        31
      ],
      [
        13766,
        36
      ],
      [
        13916,
        36
      ],
      [
        13968,
        36
      ],
      [
        14828,
        33
      ],
      [
        12858,
        34
      ],
      [
        13248,
        35
      ],
      [
        13868,
        36
      ],
      [
        14088,
        36
      ],
      [
        14280,
        35
      ],
      [
        14778,
        34
      ],
      [
        13368,
        35
      ],
      [
        13560,
        36
      ],
      [
        13167,
        33
      ],
      [
        15184,
        33
      ],
      [
        12559,
        31
      ],
      [
        14401,
        36
      ],
      [
        14454,
        30
      ],
      [
        14821,
        31
      ],
      [
        13681,
        34
      ],
      [
        13734,
        33
      ],
      [
        14146,
        33
      ],
      [
        14556,
        37
      ],
      [
        13426,
        35
      ],
      [
        13836,
        36
      ],
      [
        14018,
        33
      ],
      [
        14360,
        32
      ],
      [
        12920,
        33
      ],
      [
        13298,
        32
      ],
      [
        12691,
        35
      ],
      [
        12522,
        33
      ],
      [
        12899,
        36
      ],
      [
        13077,
        37
      ],
      [
        13395,
        34
      ],
      [
        13703,
        36
      ],
      [
        14115,
        36
      ],
      [
        14827,
        33
      ],
      [
        13445,
        37
      ],
      [
        13875,
        35
      ],
      [
        13977,
        34
      ],
      [
        14165,
        36
      ],
      [
        14587,
        33
      ]
    ]
  },
  "seconds": 245.75432345800004
}

Next: Compare supported-union tightening and search progress; if still low coverage, select a fresh geometry using archived receipt census. BUDGET is not an exclusion.
