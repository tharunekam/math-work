## C96 receipt-aware midpoint frontier portfolio

250 actual receipt files reconciled. Generation 70 visited 402 of 3,078 compatible tags: 252 diagnostically exhausted, 149 deferred at their node slice, one globally interrupted, leaving 2,676 unvisited. No cap at depth 9. The new search prioritizes genuinely unvisited root partitions, then deferred/interrupted, then previously exhausted tags, without excluding any tag. Within each group, order by descending sum of maximum prefix and suffix edge counts, then ascending initial half-count product. The sum is a priority heuristic only, not an assertion of compatible simultaneous maxima. Increase the first-pass slice to 4,096 nodes to seek deeper completions, retaining the exact frozen graph, catalogue, degree, forest and rational constraints. All 328 prior brute-force controls plus three priority controls must pass before the exact claim. Global budget remains 240 seconds. Diagnostic exhaustion is not a formal exclusion; no independent external review yet.

{
  "C": 96,
  "shift": 20,
  "sink": 30,
  "core_id": 5,
  "mask": 0,
  "solver": "C96 factorized exact cover with receipt-aware unvisited midpoint frontier and long-half priority",
  "source_sha256": "952120ac7d7c82ef511d88bc4df780727858ea2c1fa23bae3a53f65f9429763d",
  "exact_upper_verified": false,
  "cap_full_replay": false,
  "formal_exclusion": false,
  "full_problem_solved": false,
  "independent_external_review": false,
  "graph_sha256": "79e0edc355a3e6fa4620f8bf0df177566ef99397d55b6f0bfaf85d99b780b14b",
  "model_description_sha256": "d5f5af1b6425765ed809ae57706fa4b687bbdc8f9566953dcb3dcdbddd2a835e",
  "predecessor_model_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "predecessor_catalogue_sha256": "94002fcc2d9b5220be77deef6f5b71f5976da3bf4c7a04d8ce367a0705effe21",
  "predecessor_cpp_sha256": "3dcb5c63e13ed28ca0b9095779593ebe1171e7a2ed79746b3afdd7b26b5412ea",
  "tag_slice_nodes": 4096,
  "tag_order": "unvisited then deferred/interrupted then diagnostic exhausted; descending maximum total half edges; ascending initial half-count product",
  "prior_tag_outcomes": {
    "exhausted": 252,
    "deferred": 149,
    "interrupted": 1,
    "unvisited": 2676
  },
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
  "catalogue_seconds": 5.748980934000002,
  "cpp_source_sha256": "6a8665d47354acbdf5a565fdc81ee34f04f435b609bd17513f48c7ac82402ba9",
  "cpp_binary_sha256": "ea5aa698f655f281766c0f400bd9644fe46026c3b85e79c6e1e799087a0250ab",
  "new_model_description_sha256": "eb2b448dfea0e79627cf8cd1fd212cbc74b71658083ee415b120c7f9509230ed",
  "status": "BUDGET",
  "search": {
    "status": "BUDGET",
    "nodes": 101032,
    "row_trials": 56269789,
    "cycle_rejects": 234,
    "filtered_column_evaluations": 14928322,
    "tag_zero_prunes": 6250,
    "memo_hits": 0,
    "memo_inserts": 0,
    "cycle_lookahead_rows": 6336253,
    "cycle_zero_prunes": 1371,
    "pair_checks": 8680710,
    "pair_removed": 367730,
    "pair_zero_prunes": 23673,
    "pair_calls": 88348,
    "joint_calls": 54122,
    "joint_nodes": 950351,
    "joint_removed": 32792,
    "joint_zero_prunes": 163,
    "joint_budget": 0,
    "inherited_removed": 10295464,
    "inherited_restored": 10295464,
    "intersection_hits": 24067142,
    "joint_implication_hits": 19113677,
    "promoted_columns": 62956,
    "demoted_columns": 62956,
    "closure_rounds": 145694,
    "closure_zero_prunes": 22162,
    "midpoint_anchor0": 155,
    "midpoint_anchor1": 156,
    "initial_common_tags": 3078,
    "midpoint_zero_prunes": 0,
    "midpoint_hidden_rows": 0,
    "midpoint_scans": 0,
    "promoted_branch_nodes": 5,
    "max_depth": 8,
    "seconds": 240.083,
    "row_ids": [],
    "tag_trial_log": [
      [
        14983,
        228,
        "EXHAUSTED"
      ],
      [
        13143,
        2056,
        "EXHAUSTED"
      ],
      [
        14583,
        2600,
        "EXHAUSTED"
      ],
      [
        15085,
        218,
        "EXHAUSTED"
      ],
      [
        14863,
        198,
        "EXHAUSTED"
      ],
      [
        15268,
        267,
        "EXHAUSTED"
      ],
      [
        12783,
        522,
        "EXHAUSTED"
      ],
      [
        12703,
        497,
        "EXHAUSTED"
      ],
      [
        13023,
        677,
        "EXHAUSTED"
      ],
      [
        12517,
        676,
        "EXHAUSTED"
      ],
      [
        14995,
        1198,
        "EXHAUSTED"
      ],
      [
        14623,
        1154,
        "EXHAUSTED"
      ],
      [
        14943,
        1463,
        "EXHAUSTED"
      ],
      [
        12823,
        1640,
        "EXHAUSTED"
      ],
      [
        13245,
        1885,
        "EXHAUSTED"
      ],
      [
        14887,
        1454,
        "EXHAUSTED"
      ],
      [
        14685,
        2316,
        "EXHAUSTED"
      ],
      [
        13543,
        3647,
        "EXHAUSTED"
      ],
      [
        13863,
        4065,
        "EXHAUSTED"
      ],
      [
        13047,
        2590,
        "EXHAUSTED"
      ],
      [
        14407,
        2533,
        "EXHAUSTED"
      ],
      [
        12967,
        2964,
        "EXHAUSTED"
      ],
      [
        14007,
        4096,
        "DEFERRED"
      ],
      [
        14487,
        4096,
        "DEFERRED"
      ],
      [
        12663,
        100,
        "EXHAUSTED"
      ],
      [
        14965,
        248,
        "EXHAUSTED"
      ],
      [
        15178,
        281,
        "EXHAUSTED"
      ],
      [
        15309,
        965,
        "EXHAUSTED"
      ],
      [
        15007,
        335,
        "EXHAUSTED"
      ],
      [
        15282,
        460,
        "EXHAUSTED"
      ],
      [
        12615,
        358,
        "EXHAUSTED"
      ],
      [
        12352,
        351,
        "EXHAUSTED"
      ],
      [
        12468,
        431,
        "EXHAUSTED"
      ],
      [
        12805,
        801,
        "EXHAUSTED"
      ],
      [
        13125,
        803,
        "EXHAUSTED"
      ],
      [
        14555,
        744,
        "EXHAUSTED"
      ],
      [
        14875,
        943,
        "EXHAUSTED"
      ],
      [
        12835,
        709,
        "EXHAUSTED"
      ],
      [
        14725,
        696,
        "EXHAUSTED"
      ],
      [
        15045,
        1234,
        "EXHAUSTED"
      ],
      [
        14503,
        841,
        "EXHAUSTED"
      ],
      [
        12396,
        587,
        "EXHAUSTED"
      ],
      [
        14675,
        1458,
        "EXHAUSTED"
      ],
      [
        12875,
        2289,
        "EXHAUSTED"
      ],
      [
        12687,
        684,
        "EXHAUSTED"
      ],
      [
        12583,
        940,
        "EXHAUSTED"
      ],
      [
        13423,
        1795,
        "EXHAUSTED"
      ],
      [
        14143,
        1311,
        "EXHAUSTED"
      ],
      [
        14463,
        1471,
        "EXHAUSTED"
      ],
      [
        15063,
        1016,
        "EXHAUSTED"
      ],
      [
        12983,
        2233,
        "EXHAUSTED"
      ],
      [
        14635,
        2242,
        "EXHAUSTED"
      ],
      [
        15199,
        1307,
        "EXHAUSTED"
      ],
      [
        12925,
        1481,
        "EXHAUSTED"
      ],
      [
        13063,
        1192,
        "EXHAUSTED"
      ],
      [
        12433,
        855,
        "EXHAUSTED"
      ],
      [
        12855,
        829,
        "EXHAUSTED"
      ],
      [
        14989,
        881,
        "EXHAUSTED"
      ],
      [
        12536,
        904,
        "EXHAUSTED"
      ],
      [
        12847,
        1001,
        "EXHAUSTED"
      ],
      [
        14767,
        836,
        "EXHAUSTED"
      ],
      [
        15087,
        1683,
        "EXHAUSTED"
      ],
      [
        14423,
        3222,
        "EXHAUSTED"
      ],
      [
        12895,
        2484,
        "EXHAUSTED"
      ],
      [
        13645,
        3154,
        "EXHAUSTED"
      ],
      [
        13965,
        3863,
        "EXHAUSTED"
      ],
      [
        13183,
        2662,
        "EXHAUSTED"
      ],
      [
        13503,
        2674,
        "EXHAUSTED"
      ],
      [
        14223,
        2638,
        "BUDGET"
      ]
    ]
  },
  "seconds": 247.95928114400002
}

Next: Reconcile distinct tag coverage, compare long-half scheduling and depth with generation 70, and continue the unvisited frontier or change geometry. BUDGET is not an exclusion.
