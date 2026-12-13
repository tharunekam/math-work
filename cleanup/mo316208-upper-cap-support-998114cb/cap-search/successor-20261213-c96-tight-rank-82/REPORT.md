## C96 tight graphic-prefix contraction support

Generation 81 reconciled 270 receipts and passed 572 controls; 177989 nodes, 91 new partitions, 12 diagnostic exhaustions, 41/77 physical edges, 3924 local rank prunes in 128117 calls. Cumulative coverage 1876/3078 with 615 diagnostically exhausted. The first attempt (run 49164789959, source 21e6677d934490d36fa14f57780a3b51676e0524) failed before claim at the generation 81 manifest census: the 270-file historical replay incorrectly included the two newer receipts. The repair restricts that replay to prior81; the subsequent full 272-file audit, hashes, controls and mathematical search are unchanged. This successor reconciles all 272 actual receipts and pinned graph/catalogue bytes before the fresh claim. If pairwise row-disjoint mandatory domains have sum of minimum row edge counts equal to the graphic rank of their union after contracting the selected forest, any feasible completion must choose a basis of that union. The basis induces exactly the same connected components as the union. A candidate row from the next disjoint mandatory domain that creates a cycle after this contraction is unsupported, and an empty supported domain is impossible. The union is kept as a relaxation and row deletions are deferred to the existing reversible removal path. No pruning on an incomplete scan. Preserve the generation81 rank threshold and every earlier control; 30 extra exhaustive subset fixtures, 240 seconds and 2048-node slices, unvisited partitions first. No formal exclusion or independent external review claimed.

{
  "C": 96,
  "shift": 20,
  "sink": 30,
  "core_id": 5,
  "mask": 0,
  "solver": "C96 factorized exact cover with tight graphic-prefix contraction support",
  "source_sha256": "fc1dbcd5f0b76c5a6878a666339eae2c25da9b56ecac6404465758212193d54e",
  "exact_upper_verified": false,
  "cap_full_replay": false,
  "formal_exclusion": false,
  "full_problem_solved": false,
  "independent_external_review": false,
  "graph_sha256": "79e0edc355a3e6fa4620f8bf0df177566ef99397d55b6f0bfaf85d99b780b14b",
  "model_description_sha256": "d5f5af1b6425765ed809ae57706fa4b687bbdc8f9566953dcb3dcdbddd2a835e",
  "predecessor_model_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "predecessor_catalogue_sha256": "94002fcc2d9b5220be77deef6f5b71f5976da3bf4c7a04d8ce367a0705effe21",
  "predecessor_cpp_sha256": "f3dd86c1c08fc813710cf0a4ff1d5713562019696c063f316f3a2d03e0e741bd",
  "tag_slice_nodes": 2048,
  "degree_projection_min_physical_edges": 24,
  "domain_rank_min_physical_edges": 16,
  "domain_rank_max_groups": 16,
  "domain_rank_max_raw_domain": 16,
  "global_rank_enabled": false,
  "tag_order": "unvisited first then unfinished then diagnostic exhaustions, all retained",
  "tight_rank_contraction_support": true,
  "prior_tag_outcomes": {
    "exhausted": 615,
    "deferred": 1249,
    "interrupted": 12,
    "unvisited": 1202
  },
  "root_pair_budget": 2000000,
  "pole_hall_max_raw_domain": 16,
  "pole_hall_max_groups": 16,
  "value_order": "unchanged generation76 scarcity and edge ordering",
  "matching_support": "Unchanged exact pole matching and reservation; secondary-column projection postponed until 24 physical edges on full catalogue. Tiny correctness controls keep projection enabled.",
  "audit_manifest_sha256": "9929eadaf7ed72fa37e7414193f23d68268bae683d9a849f5cb230883431c2eb",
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
  "catalogue_seconds": 5.733728048999993,
  "cpp_source_sha256": "6119dcfca90ebae06baec96f20adeb22f1f691c09a7fd064fe38c7d97e2403f5",
  "cpp_binary_sha256": "1076e70efbbe08c37bb0f8a9e96d1e0e60fb053688d98c5d782eba98f6aae8b0",
  "new_model_description_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "status": "BUDGET",
  "search": {
    "status": "BUDGET",
    "nodes": 171898,
    "row_trials": 172504,
    "cycle_rejects": 619,
    "filtered_column_evaluations": 24895116,
    "tag_zero_prunes": 2549,
    "memo_hits": 0,
    "memo_inserts": 0,
    "cycle_lookahead_rows": 10863552,
    "cycle_zero_prunes": 1885,
    "pair_checks": 17053589,
    "pair_removed": 600193,
    "pair_zero_prunes": 28194,
    "pair_calls": 161183,
    "root_pair_checks": 726662,
    "root_pair_domains": 3078,
    "root_compatible_pairs": 726662,
    "root_pair_empty_tags": 0,
    "root_pair_unsupported_rows": 0,
    "root_pair_applied": 0,
    "root_pair_restored": 0,
    "joint_calls": 111288,
    "joint_nodes": 1780125,
    "joint_removed": 53301,
    "joint_zero_prunes": 175,
    "joint_budget": 0,
    "inherited_removed": 26086351,
    "inherited_restored": 26086351,
    "intersection_hits": 69371135,
    "joint_implication_hits": 44479161,
    "promoted_columns": 234509,
    "demoted_columns": 234509,
    "closure_rounds": 218501,
    "closure_zero_prunes": 48536,
    "midpoint_anchor0": 155,
    "midpoint_anchor1": 156,
    "initial_common_tags": 3078,
    "midpoint_zero_prunes": 0,
    "midpoint_hidden_rows": 0,
    "midpoint_scans": 0,
    "promoted_branch_nodes": 13,
    "pole_hall_calls": 153784,
    "pole_hall_prunes": 42407,
    "pole_hall_groups": 778118,
    "degree_hall_calls": 38968,
    "degree_hall_prunes": 1076,
    "degree_hall_removed": 45433,
    "degree_hall_forced": 59249,
    "degree_hall_reserved": 318951,
    "degree_hall_replays": 0,
    "reservation_scans": 1205399,
    "reservation_removed": 554246,
    "matching_forced": 177706,
    "matching_removed": 51550,
    "matching_replays": 0,
    "tight_rank_enabled": 1,
    "tight_rank_checks": 69747,
    "tight_rank_removed": 12888,
    "tight_rank_prunes": 3094,
    "local_rank_enabled": 1,
    "local_rank_calls": 123064,
    "local_rank_prunes": 1354,
    "local_rank_scans": 5031930,
    "rank_enabled": 0,
    "rank_calls": 0,
    "rank_prunes": 0,
    "rank_aborts": 0,
    "rank_scans": 0,
    "max_physical_edges": 39,
    "ordered_branch_nodes": 41302,
    "max_depth": 8,
    "seconds": 240.077,
    "row_ids": [],
    "tag_trial_log": [
      [
        14959,
        2048,
        "DEFERRED"
      ],
      [
        15019,
        2048,
        "DEFERRED"
      ],
      [
        12434,
        2048,
        "DEFERRED"
      ],
      [
        13989,
        2048,
        "DEFERRED"
      ],
      [
        13254,
        2048,
        "DEFERRED"
      ],
      [
        13356,
        2048,
        "DEFERRED"
      ],
      [
        14214,
        2048,
        "DEFERRED"
      ],
      [
        14326,
        2048,
        "DEFERRED"
      ],
      [
        13494,
        2048,
        "DEFERRED"
      ],
      [
        14488,
        2048,
        "DEFERRED"
      ],
      [
        14600,
        2048,
        "DEFERRED"
      ],
      [
        12988,
        2048,
        "DEFERRED"
      ],
      [
        13768,
        2048,
        "DEFERRED"
      ],
      [
        12943,
        1719,
        "EXHAUSTED"
      ],
      [
        13915,
        2048,
        "DEFERRED"
      ],
      [
        14703,
        1903,
        "EXHAUSTED"
      ],
      [
        12689,
        2048,
        "DEFERRED"
      ],
      [
        13045,
        2048,
        "DEFERRED"
      ],
      [
        13263,
        1881,
        "EXHAUSTED"
      ],
      [
        13595,
        2048,
        "DEFERRED"
      ],
      [
        14065,
        2048,
        "DEFERRED"
      ],
      [
        14383,
        1625,
        "EXHAUSTED"
      ],
      [
        13365,
        2048,
        "DEFERRED"
      ],
      [
        14017,
        2048,
        "DEFERRED"
      ],
      [
        14177,
        2048,
        "DEFERRED"
      ],
      [
        14497,
        2048,
        "DEFERRED"
      ],
      [
        13457,
        2048,
        "DEFERRED"
      ],
      [
        13649,
        2048,
        "DEFERRED"
      ],
      [
        13697,
        2048,
        "DEFERRED"
      ],
      [
        13777,
        2048,
        "DEFERRED"
      ],
      [
        13324,
        2048,
        "DEFERRED"
      ],
      [
        14044,
        2048,
        "DEFERRED"
      ],
      [
        12775,
        922,
        "EXHAUSTED"
      ],
      [
        12877,
        2048,
        "DEFERRED"
      ],
      [
        14391,
        975,
        "EXHAUSTED"
      ],
      [
        14627,
        1678,
        "EXHAUSTED"
      ],
      [
        13363,
        2048,
        "DEFERRED"
      ],
      [
        14083,
        2048,
        "DEFERRED"
      ],
      [
        13671,
        1799,
        "EXHAUSTED"
      ],
      [
        13582,
        2048,
        "DEFERRED"
      ],
      [
        14062,
        2048,
        "DEFERRED"
      ],
      [
        13342,
        2048,
        "DEFERRED"
      ],
      [
        14525,
        2048,
        "DEFERRED"
      ],
      [
        12747,
        2048,
        "DEFERRED"
      ],
      [
        12815,
        2048,
        "DEFERRED"
      ],
      [
        14475,
        2048,
        "DEFERRED"
      ],
      [
        14907,
        2048,
        "DEFERRED"
      ],
      [
        15284,
        1985,
        "EXHAUSTED"
      ],
      [
        12867,
        2048,
        "DEFERRED"
      ],
      [
        14595,
        2048,
        "DEFERRED"
      ],
      [
        14763,
        2048,
        "DEFERRED"
      ],
      [
        14883,
        2048,
        "DEFERRED"
      ],
      [
        12911,
        2048,
        "DEFERRED"
      ],
      [
        12969,
        2048,
        "DEFERRED"
      ],
      [
        13013,
        2048,
        "DEFERRED"
      ],
      [
        13137,
        2048,
        "DEFERRED"
      ],
      [
        13155,
        2048,
        "DEFERRED"
      ],
      [
        13973,
        2048,
        "DEFERRED"
      ],
      [
        14283,
        2048,
        "DEFERRED"
      ],
      [
        14529,
        2048,
        "DEFERRED"
      ],
      [
        14711,
        2048,
        "DEFERRED"
      ],
      [
        14769,
        2048,
        "DEFERRED"
      ],
      [
        14813,
        2048,
        "DEFERRED"
      ],
      [
        15166,
        2048,
        "DEFERRED"
      ],
      [
        13563,
        2048,
        "DEFERRED"
      ],
      [
        14025,
        2048,
        "DEFERRED"
      ],
      [
        12963,
        2048,
        "DEFERRED"
      ],
      [
        13185,
        2048,
        "DEFERRED"
      ],
      [
        13253,
        2048,
        "DEFERRED"
      ],
      [
        13305,
        2048,
        "DEFERRED"
      ],
      [
        13382,
        2048,
        "DEFERRED"
      ],
      [
        14004,
        2048,
        "DEFERRED"
      ],
      [
        14416,
        2048,
        "DEFERRED"
      ],
      [
        13065,
        2048,
        "DEFERRED"
      ],
      [
        13434,
        2048,
        "DEFERRED"
      ],
      [
        14102,
        2048,
        "DEFERRED"
      ],
      [
        14154,
        2048,
        "DEFERRED"
      ],
      [
        13604,
        2048,
        "DEFERRED"
      ],
      [
        13696,
        2048,
        "DEFERRED"
      ],
      [
        14324,
        2048,
        "DEFERRED"
      ],
      [
        14515,
        1562,
        "EXHAUSTED"
      ],
      [
        13475,
        1844,
        "EXHAUSTED"
      ],
      [
        13795,
        1921,
        "EXHAUSTED"
      ],
      [
        14195,
        1751,
        "EXHAUSTED"
      ],
      [
        13654,
        2048,
        "DEFERRED"
      ],
      [
        12966,
        2048,
        "DEFERRED"
      ],
      [
        13068,
        829,
        "BUDGET"
      ]
    ],
    "tag_edge_coverage": [
      [
        14959,
        32
      ],
      [
        15019,
        33
      ],
      [
        12434,
        35
      ],
      [
        13989,
        36
      ],
      [
        13254,
        34
      ],
      [
        13356,
        35
      ],
      [
        14214,
        33
      ],
      [
        14326,
        33
      ],
      [
        13494,
        36
      ],
      [
        14488,
        35
      ],
      [
        14600,
        36
      ],
      [
        12988,
        32
      ],
      [
        13768,
        33
      ],
      [
        12943,
        36
      ],
      [
        13915,
        36
      ],
      [
        14703,
        37
      ],
      [
        12689,
        35
      ],
      [
        13045,
        34
      ],
      [
        13263,
        37
      ],
      [
        13595,
        36
      ],
      [
        14065,
        35
      ],
      [
        14383,
        36
      ],
      [
        13365,
        35
      ],
      [
        14017,
        34
      ],
      [
        14177,
        34
      ],
      [
        14497,
        35
      ],
      [
        13457,
        34
      ],
      [
        13649,
        34
      ],
      [
        13697,
        36
      ],
      [
        13777,
        36
      ],
      [
        13324,
        33
      ],
      [
        14044,
        36
      ],
      [
        12775,
        33
      ],
      [
        12877,
        32
      ],
      [
        14391,
        31
      ],
      [
        14627,
        39
      ],
      [
        13363,
        34
      ],
      [
        14083,
        34
      ],
      [
        13671,
        35
      ],
      [
        13582,
        36
      ],
      [
        14062,
        34
      ],
      [
        13342,
        32
      ],
      [
        14525,
        35
      ],
      [
        12747,
        34
      ],
      [
        12815,
        36
      ],
      [
        14475,
        38
      ],
      [
        14907,
        37
      ],
      [
        15284,
        34
      ],
      [
        12867,
        35
      ],
      [
        14595,
        36
      ],
      [
        14763,
        35
      ],
      [
        14883,
        33
      ],
      [
        12911,
        35
      ],
      [
        12969,
        36
      ],
      [
        13013,
        34
      ],
      [
        13137,
        37
      ],
      [
        13155,
        35
      ],
      [
        13973,
        35
      ],
      [
        14283,
        33
      ],
      [
        14529,
        33
      ],
      [
        14711,
        34
      ],
      [
        14769,
        34
      ],
      [
        14813,
        33
      ],
      [
        15166,
        34
      ],
      [
        13563,
        34
      ],
      [
        14025,
        34
      ],
      [
        12963,
        34
      ],
      [
        13185,
        35
      ],
      [
        13253,
        35
      ],
      [
        13305,
        34
      ],
      [
        13382,
        37
      ],
      [
        14004,
        34
      ],
      [
        14416,
        34
      ],
      [
        13065,
        33
      ],
      [
        13434,
        36
      ],
      [
        14102,
        35
      ],
      [
        14154,
        37
      ],
      [
        13604,
        38
      ],
      [
        13696,
        37
      ],
      [
        14324,
        33
      ],
      [
        14515,
        38
      ],
      [
        13475,
        34
      ],
      [
        13795,
        36
      ],
      [
        14195,
        37
      ],
      [
        13654,
        33
      ],
      [
        12966,
        34
      ],
      [
        13068,
        32
      ]
    ]
  },
  "seconds": 247.88175557099999
}

Next: Measure tight-prefix contraction support deletions, prune counts and coverage; consider fresh geometry if ineffective. BUDGET is not an exclusion.
