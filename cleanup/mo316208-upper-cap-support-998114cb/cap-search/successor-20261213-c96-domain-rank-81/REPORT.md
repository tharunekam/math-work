## C96 disjoint mandatory-domain prefix graphic-rank screening

Generation 80 reconciled 268 receipts and passed 542 controls; 228923 nodes, 118 previously unvisited partitions, 19 diagnostic exhaustions, 38/77 physical edges. Its global rank screen gave no prunes in 197 calls. Cumulative coverage 1785/3078, 603 diagnostically exhausted. This successor rechecks all 270 actual receipts and frozen input hashes before a fresh claim. Existing pole-Hall screening selects mandatory columns with pairwise disjoint live row domains. A completion must select a distinct row from each. In every prefix, the sum of minimum physical edge counts of the domains lower-bounds the forest edges selected from those rows. Contract the current forest; the graphic rank of the union of all live candidate edges in that prefix upper-bounds any compatible acyclic selection. A complete deficient prefix is an exact local obstruction even if global rank is sufficient. All other candidate rows remain. The old global rank check is disabled in this mode; secondary matching is unchanged. New local test activates from 16 physical edges, at most 16 domains of raw size at most 16. All midpoint partitions retained, fresh first, 2048-node slices, 240-second budget. Replay 542 previous controls and 30 new exact oracle controls. No formal exclusion or independent external review claimed.

{
  "C": 96,
  "shift": 20,
  "sink": 30,
  "core_id": 5,
  "mask": 0,
  "solver": "C96 factorized exact cover with disjoint-domain prefix graphic rank",
  "source_sha256": "c1a7bbdd253dd39070f5d29d41c20074ea796dc24744d1214c9803afc6403c7c",
  "exact_upper_verified": false,
  "cap_full_replay": false,
  "formal_exclusion": false,
  "full_problem_solved": false,
  "independent_external_review": false,
  "graph_sha256": "79e0edc355a3e6fa4620f8bf0df177566ef99397d55b6f0bfaf85d99b780b14b",
  "model_description_sha256": "d5f5af1b6425765ed809ae57706fa4b687bbdc8f9566953dcb3dcdbddd2a835e",
  "predecessor_model_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "predecessor_catalogue_sha256": "94002fcc2d9b5220be77deef6f5b71f5976da3bf4c7a04d8ce367a0705effe21",
  "predecessor_cpp_sha256": "356374140678490e2dfe9e4c9f6fc1b9b6a165b6d16ac077cf80e1e14c7eec98",
  "tag_slice_nodes": 2048,
  "degree_projection_min_physical_edges": 24,
  "domain_rank_min_physical_edges": 16,
  "domain_rank_max_groups": 16,
  "domain_rank_max_raw_domain": 16,
  "global_rank_enabled": false,
  "tag_order": "unvisited first then unfinished then diagnostic exhaustions, all retained",
  "prior_tag_outcomes": {
    "exhausted": 603,
    "deferred": 1171,
    "interrupted": 11,
    "unvisited": 1293
  },
  "root_pair_budget": 2000000,
  "pole_hall_max_raw_domain": 16,
  "pole_hall_max_groups": 16,
  "value_order": "unchanged generation76 scarcity and edge ordering",
  "matching_support": "Unchanged exact pole matching and reservation; secondary-column projection postponed until 24 physical edges on full catalogue. Tiny correctness controls keep projection enabled.",
  "audit_manifest_sha256": "1ea3dc43601fc598bb2f769f54d410810d2a1a52c294b3aba1d19428ea130109",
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
  "catalogue_seconds": 5.235087781000004,
  "cpp_source_sha256": "f3dd86c1c08fc813710cf0a4ff1d5713562019696c063f316f3a2d03e0e741bd",
  "cpp_binary_sha256": "fcf211e6c1347734514a10935cfe09e86f76cf94ce3050b169b663ccb0058887",
  "new_model_description_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "status": "BUDGET",
  "search": {
    "status": "BUDGET",
    "nodes": 177989,
    "row_trials": 178562,
    "cycle_rejects": 585,
    "filtered_column_evaluations": 26094235,
    "tag_zero_prunes": 1999,
    "memo_hits": 0,
    "memo_inserts": 0,
    "cycle_lookahead_rows": 11586295,
    "cycle_zero_prunes": 2501,
    "pair_checks": 18298626,
    "pair_removed": 641370,
    "pair_zero_prunes": 29981,
    "pair_calls": 169890,
    "root_pair_checks": 726662,
    "root_pair_domains": 3078,
    "root_compatible_pairs": 726662,
    "root_pair_empty_tags": 0,
    "root_pair_unsupported_rows": 0,
    "root_pair_applied": 0,
    "root_pair_restored": 0,
    "joint_calls": 116500,
    "joint_nodes": 1924915,
    "joint_removed": 57861,
    "joint_zero_prunes": 203,
    "joint_budget": 0,
    "inherited_removed": 26999662,
    "inherited_restored": 26999662,
    "intersection_hits": 72096926,
    "joint_implication_hits": 46506867,
    "promoted_columns": 244569,
    "demoted_columns": 244569,
    "closure_rounds": 229182,
    "closure_zero_prunes": 51239,
    "midpoint_anchor0": 155,
    "midpoint_anchor1": 156,
    "initial_common_tags": 3078,
    "midpoint_zero_prunes": 0,
    "midpoint_hidden_rows": 0,
    "midpoint_scans": 0,
    "promoted_branch_nodes": 8,
    "pole_hall_calls": 160513,
    "pole_hall_prunes": 43353,
    "pole_hall_groups": 829690,
    "degree_hall_calls": 37835,
    "degree_hall_prunes": 1015,
    "degree_hall_removed": 44893,
    "degree_hall_forced": 58087,
    "degree_hall_reserved": 305100,
    "degree_hall_replays": 0,
    "reservation_scans": 1274746,
    "reservation_removed": 594468,
    "matching_forced": 183713,
    "matching_removed": 59008,
    "matching_replays": 0,
    "local_rank_enabled": 1,
    "local_rank_calls": 128117,
    "local_rank_prunes": 3924,
    "local_rank_scans": 5388462,
    "rank_enabled": 0,
    "rank_calls": 0,
    "rank_prunes": 0,
    "rank_aborts": 0,
    "rank_scans": 0,
    "max_physical_edges": 41,
    "ordered_branch_nodes": 42715,
    "max_depth": 9,
    "seconds": 240.095,
    "row_ids": [],
    "tag_trial_log": [
      [
        13546,
        2048,
        "DEFERRED"
      ],
      [
        13854,
        2048,
        "DEFERRED"
      ],
      [
        14266,
        2048,
        "DEFERRED"
      ],
      [
        14916,
        2048,
        "DEFERRED"
      ],
      [
        12560,
        2048,
        "DEFERRED"
      ],
      [
        14720,
        2048,
        "DEFERRED"
      ],
      [
        13165,
        1676,
        "EXHAUSTED"
      ],
      [
        13383,
        1696,
        "EXHAUSTED"
      ],
      [
        14103,
        1376,
        "EXHAUSTED"
      ],
      [
        14303,
        2048,
        "DEFERRED"
      ],
      [
        14389,
        1400,
        "EXHAUSTED"
      ],
      [
        14699,
        1388,
        "EXHAUSTED"
      ],
      [
        12741,
        2048,
        "DEFERRED"
      ],
      [
        13485,
        2048,
        "DEFERRED"
      ],
      [
        13583,
        2048,
        "DEFERRED"
      ],
      [
        13669,
        2048,
        "DEFERRED"
      ],
      [
        13783,
        1761,
        "EXHAUSTED"
      ],
      [
        14405,
        2048,
        "DEFERRED"
      ],
      [
        12934,
        2048,
        "DEFERRED"
      ],
      [
        13685,
        2048,
        "DEFERRED"
      ],
      [
        14205,
        2048,
        "DEFERRED"
      ],
      [
        14355,
        2048,
        "DEFERRED"
      ],
      [
        13036,
        2048,
        "DEFERRED"
      ],
      [
        13885,
        2048,
        "DEFERRED"
      ],
      [
        14645,
        2048,
        "DEFERRED"
      ],
      [
        13635,
        2048,
        "DEFERRED"
      ],
      [
        14646,
        2048,
        "DEFERRED"
      ],
      [
        13174,
        2048,
        "DEFERRED"
      ],
      [
        13894,
        2048,
        "DEFERRED"
      ],
      [
        14168,
        2048,
        "DEFERRED"
      ],
      [
        14920,
        2048,
        "DEFERRED"
      ],
      [
        13308,
        2048,
        "DEFERRED"
      ],
      [
        13448,
        2048,
        "DEFERRED"
      ],
      [
        14302,
        2048,
        "DEFERRED"
      ],
      [
        12964,
        2048,
        "DEFERRED"
      ],
      [
        14404,
        2048,
        "DEFERRED"
      ],
      [
        13518,
        2048,
        "DEFERRED"
      ],
      [
        13930,
        2048,
        "DEFERRED"
      ],
      [
        14238,
        2048,
        "DEFERRED"
      ],
      [
        13620,
        2048,
        "DEFERRED"
      ],
      [
        13754,
        2048,
        "DEFERRED"
      ],
      [
        14340,
        2048,
        "DEFERRED"
      ],
      [
        12490,
        857,
        "EXHAUSTED"
      ],
      [
        12907,
        2048,
        "DEFERRED"
      ],
      [
        12975,
        2048,
        "DEFERRED"
      ],
      [
        13095,
        1047,
        "EXHAUSTED"
      ],
      [
        12751,
        1682,
        "EXHAUSTED"
      ],
      [
        12853,
        2048,
        "DEFERRED"
      ],
      [
        13197,
        2048,
        "DEFERRED"
      ],
      [
        13763,
        2048,
        "DEFERRED"
      ],
      [
        14123,
        2048,
        "DEFERRED"
      ],
      [
        14441,
        2048,
        "DEFERRED"
      ],
      [
        14603,
        2048,
        "DEFERRED"
      ],
      [
        14689,
        2048,
        "DEFERRED"
      ],
      [
        14947,
        1663,
        "EXHAUSTED"
      ],
      [
        15067,
        2048,
        "DEFERRED"
      ],
      [
        13351,
        2048,
        "DEFERRED"
      ],
      [
        13403,
        2048,
        "DEFERRED"
      ],
      [
        13813,
        2048,
        "DEFERRED"
      ],
      [
        14071,
        1332,
        "EXHAUSTED"
      ],
      [
        14749,
        1284,
        "EXHAUSTED"
      ],
      [
        14929,
        2048,
        "DEFERRED"
      ],
      [
        15187,
        2048,
        "DEFERRED"
      ],
      [
        13025,
        2048,
        "DEFERRED"
      ],
      [
        13043,
        2048,
        "DEFERRED"
      ],
      [
        13093,
        2048,
        "DEFERRED"
      ],
      [
        14494,
        2048,
        "DEFERRED"
      ],
      [
        13534,
        2048,
        "DEFERRED"
      ],
      [
        13542,
        2048,
        "DEFERRED"
      ],
      [
        13902,
        2048,
        "DEFERRED"
      ],
      [
        13946,
        2048,
        "DEFERRED"
      ],
      [
        14254,
        2048,
        "DEFERRED"
      ],
      [
        14262,
        2048,
        "DEFERRED"
      ],
      [
        14382,
        2048,
        "DEFERRED"
      ],
      [
        14596,
        2048,
        "DEFERRED"
      ],
      [
        12746,
        2048,
        "DEFERRED"
      ],
      [
        13226,
        2048,
        "DEFERRED"
      ],
      [
        12848,
        2048,
        "DEFERRED"
      ],
      [
        12880,
        2048,
        "DEFERRED"
      ],
      [
        13662,
        2048,
        "DEFERRED"
      ],
      [
        15040,
        2048,
        "DEFERRED"
      ],
      [
        14534,
        2048,
        "DEFERRED"
      ],
      [
        13046,
        2048,
        "DEFERRED"
      ],
      [
        14636,
        2048,
        "DEFERRED"
      ],
      [
        13844,
        2048,
        "DEFERRED"
      ],
      [
        14588,
        2048,
        "DEFERRED"
      ],
      [
        13896,
        2048,
        "DEFERRED"
      ],
      [
        14256,
        2048,
        "DEFERRED"
      ],
      [
        14448,
        2048,
        "DEFERRED"
      ],
      [
        13536,
        2048,
        "DEFERRED"
      ],
      [
        14709,
        1083,
        "BUDGET"
      ]
    ],
    "tag_edge_coverage": [
      [
        13546,
        33
      ],
      [
        13854,
        33
      ],
      [
        14266,
        35
      ],
      [
        14916,
        33
      ],
      [
        12560,
        32
      ],
      [
        14720,
        33
      ],
      [
        13165,
        37
      ],
      [
        13383,
        37
      ],
      [
        14103,
        36
      ],
      [
        14303,
        41
      ],
      [
        14389,
        36
      ],
      [
        14699,
        36
      ],
      [
        12741,
        34
      ],
      [
        13485,
        34
      ],
      [
        13583,
        35
      ],
      [
        13669,
        37
      ],
      [
        13783,
        33
      ],
      [
        14405,
        40
      ],
      [
        12934,
        32
      ],
      [
        13685,
        34
      ],
      [
        14205,
        39
      ],
      [
        14355,
        35
      ],
      [
        13036,
        36
      ],
      [
        13885,
        32
      ],
      [
        14645,
        36
      ],
      [
        13635,
        34
      ],
      [
        14646,
        36
      ],
      [
        13174,
        33
      ],
      [
        13894,
        34
      ],
      [
        14168,
        34
      ],
      [
        14920,
        33
      ],
      [
        13308,
        35
      ],
      [
        13448,
        35
      ],
      [
        14302,
        36
      ],
      [
        12964,
        39
      ],
      [
        14404,
        36
      ],
      [
        13518,
        33
      ],
      [
        13930,
        32
      ],
      [
        14238,
        33
      ],
      [
        13620,
        35
      ],
      [
        13754,
        34
      ],
      [
        14340,
        36
      ],
      [
        12490,
        35
      ],
      [
        12907,
        35
      ],
      [
        12975,
        35
      ],
      [
        13095,
        33
      ],
      [
        12751,
        32
      ],
      [
        12853,
        34
      ],
      [
        13197,
        33
      ],
      [
        13763,
        34
      ],
      [
        14123,
        33
      ],
      [
        14441,
        34
      ],
      [
        14603,
        33
      ],
      [
        14689,
        34
      ],
      [
        14947,
        33
      ],
      [
        15067,
        36
      ],
      [
        13351,
        31
      ],
      [
        13403,
        33
      ],
      [
        13813,
        33
      ],
      [
        14071,
        32
      ],
      [
        14749,
        32
      ],
      [
        14929,
        36
      ],
      [
        15187,
        36
      ],
      [
        13025,
        37
      ],
      [
        13043,
        34
      ],
      [
        13093,
        33
      ],
      [
        14494,
        33
      ],
      [
        13534,
        34
      ],
      [
        13542,
        32
      ],
      [
        13902,
        34
      ],
      [
        13946,
        33
      ],
      [
        14254,
        32
      ],
      [
        14262,
        34
      ],
      [
        14382,
        34
      ],
      [
        14596,
        34
      ],
      [
        12746,
        33
      ],
      [
        13226,
        34
      ],
      [
        12848,
        35
      ],
      [
        12880,
        32
      ],
      [
        13662,
        33
      ],
      [
        15040,
        33
      ],
      [
        14534,
        34
      ],
      [
        13046,
        35
      ],
      [
        14636,
        38
      ],
      [
        13844,
        37
      ],
      [
        14588,
        36
      ],
      [
        13896,
        38
      ],
      [
        14256,
        35
      ],
      [
        14448,
        35
      ],
      [
        13536,
        37
      ],
      [
        14709,
        39
      ]
    ]
  },
  "seconds": 247.13475819
}

Next: Measure disjoint-domain rank deductions and coverage; consider fresh geometry or exact support cuts if ineffective. BUDGET is not an exclusion.
