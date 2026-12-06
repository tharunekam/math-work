# C106 core5 residual-support repair

Pinned input bb2f0ffe35d695f9e02b071f391cecbeecb20bfe. The 10 neutral rows covering 110 slots were independently replayed in the previous checkpoint. Count every catalogue row by its exact conflict mask against those 10 rows, then use subset zeta sums to compute the available support at every uncovered slot for each retained subset. Zero support excludes only that specific fixed subset in this incomplete catalogue, not the full mathematical domain. For up to three diverse high-coverage feasible subsets, retain exactly the fixed rows and the rows disjoint from their slots; every fixed slot then has its unique row, so a full exact cover necessarily contains all retained rows. Original IDs are mapped back before independent exact rational and acyclicity checks.

{
  "viable": 751,
  "selected": [
    {
      "mask": 767,
      "fixed_ids": [
        13,
        21,
        75,
        734,
        735,
        758,
        1342,
        4242,
        684024
      ],
      "fixed_slots": 86,
      "zero_support_slots": [],
      "min_support": 2,
      "rows_allowed": 115
    },
    {
      "mask": 447,
      "fixed_ids": [
        13,
        21,
        75,
        734,
        735,
        758,
        4242,
        338406
      ],
      "fixed_slots": 74,
      "zero_support_slots": [],
      "min_support": 1,
      "rows_allowed": 520
    },
    {
      "mask": 755,
      "fixed_ids": [
        13,
        21,
        735,
        758,
        1342,
        4242,
        684024
      ],
      "fixed_slots": 74,
      "zero_support_slots": [],
      "min_support": 1,
      "rows_allowed": 200
    }
  ],
  "full_partial": {
    "mask": 1023,
    "fixed_ids": [
      13,
      21,
      75,
      734,
      735,
      758,
      1342,
      4242,
      338406,
      684024
    ],
    "fixed_slots": 110,
    "zero_support_slots": [
      1,
      15,
      19,
      22,
      23,
      25,
      26,
      28,
      31,
      56,
      59,
      60,
      62,
      64,
      65,
      69,
      72,
      73,
      74,
      75,
      79,
      81,
      88,
      89,
      101,
      102,
      109,
      112,
      114,
      115,
      116,
      117,
      120,
      122,
      123,
      125,
      126,
      127,
      128,
      129,
      131,
      144,
      149,
      157,
      164,
      171,
      172
    ],
    "min_support": 0,
    "rows_allowed": 15
  },
  "results": [
    {
      "seed": 316210,
      "exit_code": 0,
      "elapsed": 0.0018953019999941034,
      "rows": 1136550,
      "all_poles_complete": false,
      "exact_upper_verified": false,
      "cap_full_replay": false,
      "formal_exclusion": false,
      "packet_sha256": "d2dc360938525c6f90deb09d680c16a22331318378a3f1262d2fc4ba40186784",
      "variant_sha256": "edfc72d202da96284251345d23133e66bfaa92f613d76d137633f5d787e2a665",
      "binary_sha256": "6499b70efcf7448f5ddaa06054637e3b6043be1c1da14e71c338b5bee0a4ecec",
      "neighborhood": {
        "mask": 767,
        "fixed_ids": [
          13,
          21,
          75,
          734,
          735,
          758,
          1342,
          4242,
          684024
        ],
        "fixed_slots": 86,
        "zero_support_slots": [],
        "min_support": 2,
        "rows_allowed": 115
      },
      "restricted_packet_sha256": "1035daee36a19355d99e6adb415ace60cda649bc09ec930f9aeaa2b60f66a064",
      "restricted_rows": 115,
      "status": "EXHAUSTED",
      "search": {
        "status": "EXHAUSTED",
        "nodes": 12,
        "row_trials": 11,
        "cycle_rejects": 0,
        "max_depth": 10,
        "seconds": 5.0252e-05,
        "row_ids": [],
        "best_covered": 110,
        "best_ids": [
          758,
          4242,
          75,
          735,
          1342,
          13,
          21,
          684024,
          734,
          338406
        ]
      },
      "independently_replayed_slots": 110
    },
    {
      "seed": 316211,
      "exit_code": 0,
      "elapsed": 0.0036517650000007507,
      "rows": 1136550,
      "all_poles_complete": false,
      "exact_upper_verified": false,
      "cap_full_replay": false,
      "formal_exclusion": false,
      "packet_sha256": "d2dc360938525c6f90deb09d680c16a22331318378a3f1262d2fc4ba40186784",
      "variant_sha256": "edfc72d202da96284251345d23133e66bfaa92f613d76d137633f5d787e2a665",
      "binary_sha256": "6499b70efcf7448f5ddaa06054637e3b6043be1c1da14e71c338b5bee0a4ecec",
      "neighborhood": {
        "mask": 447,
        "fixed_ids": [
          13,
          21,
          75,
          734,
          735,
          758,
          4242,
          338406
        ],
        "fixed_slots": 74,
        "zero_support_slots": [],
        "min_support": 1,
        "rows_allowed": 520
      },
      "restricted_packet_sha256": "f4c5974a91ea659e1fcb32c9b7d757091e17da7f01cb95b35f54c20b2a50950d",
      "restricted_rows": 520,
      "status": "EXHAUSTED",
      "search": {
        "status": "EXHAUSTED",
        "nodes": 6,
        "row_trials": 5,
        "cycle_rejects": 0,
        "max_depth": 5,
        "seconds": 3.9268e-05,
        "row_ids": [],
        "best_covered": 40,
        "best_ids": [
          758,
          4242,
          75,
          735,
          1342
        ]
      },
      "independently_replayed_slots": 40
    },
    {
      "seed": 316212,
      "exit_code": 0,
      "elapsed": 0.003792916999998397,
      "rows": 1136550,
      "all_poles_complete": false,
      "exact_upper_verified": false,
      "cap_full_replay": false,
      "formal_exclusion": false,
      "packet_sha256": "d2dc360938525c6f90deb09d680c16a22331318378a3f1262d2fc4ba40186784",
      "variant_sha256": "edfc72d202da96284251345d23133e66bfaa92f613d76d137633f5d787e2a665",
      "binary_sha256": "6499b70efcf7448f5ddaa06054637e3b6043be1c1da14e71c338b5bee0a4ecec",
      "neighborhood": {
        "mask": 755,
        "fixed_ids": [
          13,
          21,
          735,
          758,
          1342,
          4242,
          684024
        ],
        "fixed_slots": 74,
        "zero_support_slots": [],
        "min_support": 1,
        "rows_allowed": 200
      },
      "restricted_packet_sha256": "eeab83d693ab56fedbfb755161f7be0d88ffd7c0291dfa3bd0c49875e386132f",
      "restricted_rows": 200,
      "status": "EXHAUSTED",
      "search": {
        "status": "EXHAUSTED",
        "nodes": 11,
        "row_trials": 10,
        "cycle_rejects": 0,
        "max_depth": 9,
        "seconds": 5.8807e-05,
        "row_ids": [],
        "best_covered": 104,
        "best_ids": [
          758,
          4242,
          75,
          735,
          1342,
          13,
          21,
          684024,
          338406
        ]
      },
      "independently_replayed_slots": 104
    }
  ]
}

Next: Use residual-support masks and the exact independently replayed partials to target missing neutral rows at blocked slots, or switch to a distinct direct-pole domain. Do not repeat identical global replay or fixed-subset repair. No exclusion follows from truncated catalogue or search budgets. Full cap, all 48 paths, Q orbits and official checker remain required.
