# Conditional residual degree support

Pinned predecessor f69c24ee107809352995850fd68d0eff2016f525 produced two UNKNOWN receipts and no cap. For selected arc i, a valid cap induces a perfect matching of residual tail and head slots after deleting i's endpoints and every certified incompatibility of i, including reversal, complete-row and modular conflicts. Failure of the residual matching implies x_i=0. When a matching M exists, symmetric difference with any other perfect matching decomposes into alternating cycles. Contract M edges into matched-pair vertices; an available nonmatching edge lies in some perfect matching exactly when its endpoints lie in the same strongly connected component, since a directed cycle gives an alternating exchange. Thus every unsupported residual arc j implies x_i+x_j<=1. All exact pole, row-channel and circuit equations are retained; all previous certified cuts remain valid, even if not all were added to the solver. The residual matching ignores other pair conflicts, so it is a relaxation, not a sufficient feasibility test. Test every active trigger, retain all unary cuts, and bound additional pair cuts at 100000 (omitting cuts only). Independent exhaustive small matching enumeration controls the SCC characterization. No new cuts or repeated model digest means no solve. No diagnostic solver result establishes formal exclusion.

{
  "chosen": [
    {
      "C": 106,
      "shift": 20,
      "sink": 30,
      "core_id": 5
    },
    {
      "C": 110,
      "shift": 20,
      "sink": 30,
      "core_id": 5
    }
  ],
  "results": [
    {
      "C": 106,
      "shift": 20,
      "sink": 30,
      "core_id": 5,
      "mask": 0,
      "solver": "CP-SAT conditional residual degree support",
      "base": 16,
      "source_sha256": "94827afc443a6194c1537b9e1fcdfabdfad3443d34aaf6afedf885e6464b8102",
      "exact_upper_verified": false,
      "cap_full_replay": false,
      "full_problem_solved": false,
      "formal_exclusion": false,
      "initial_arcs": 7486,
      "retained_arcs": 3081,
      "eliminated_spans": 1710,
      "modular_eliminated_arcs": 1748,
      "pruning_sha256": "7fae7eec22eb1414f5e1193fdb77b04bf6de2bcc8bc995df4ad3011bdf93d0f0",
      "conditional_hall_sha256": "6597541de57730b9f435f6f603eefc17aa73543c7c0e4f8c6a2d19f06cb98bbb",
      "conditional_hall_rounds": [
        {
          "iteration": 1,
          "input_active_arcs": 3081,
          "output_active_arcs": 2913,
          "tested_rows": 18498,
          "rejected_rows": 0,
          "removed_arcs": 168
        },
        {
          "iteration": 2,
          "input_active_arcs": 2913,
          "output_active_arcs": 2913,
          "tested_rows": 18498,
          "rejected_rows": 0,
          "removed_arcs": 0
        }
      ],
      "pair_support_sha256": "c3886fd28fa69bcd6a55855cd8e13c3349ad3c25934317f24d9ccd0476554697",
      "pair_cut_groups": 403,
      "pair_cut_literals": 200000,
      "pair_rounds": [
        {
          "iteration": 1,
          "input_active_arcs": 2913,
          "output_active_arcs": 2913,
          "tested_rows": 18498,
          "candidate_cut_groups": 18351,
          "candidate_cut_literals": 5491652,
          "rejected_rows": 0,
          "removed_arcs": 0
        }
      ],
      "arc_pair_cuts_sha256": "50f7ce4ba8c921edfa151a0868ab9a84128dc4ad4fccd601d1bf753659741f11",
      "arc_pair_tested_rows": 18498,
      "arc_pair_candidates": 149904,
      "arc_pair_added": 149904,
      "conditional_modular_sha256": "3e83ed7b987bfba35181a31dc727f53d23c50dfe61d1051383a6abd3fbf63878",
      "conditional_modular_conditions": 3284,
      "conditional_modular_candidates": 3200,
      "conditional_modular_added": 3200,
      "conditional_modular_unary": 0,
      "conditional_degree_sha256": "617c4e13ebdf263d7e4b55eef393ebca70e4ffad3cc667a48c8dd2c11c6d3681",
      "conditional_degree_conditions": 2913,
      "conditional_degree_candidates": 0,
      "conditional_degree_added": 0,
      "conditional_degree_unary": 0,
      "cycle_rejected_rows": 394,
      "channel_poles": 147,
      "channel_rows": 18498,
      "channel_sha256": "106456c50e58b9fc1f8547d7528db04c5762ae4c21d1589cbcffb8d5fa7cf339",
      "fallback_poles": 34,
      "fixed_slots": 0,
      "residual_arcs": 3081,
      "residual_slots": 174,
      "poles": 181,
      "carry_variables": 0,
      "direct_poles": 34,
      "congruence_rows": 416,
      "closure_family_size": 8,
      "contracted_components": 92,
      "model_sha256": "5e20c1e42003de1e30c08852db998d187aef4e290764e534492c18e80f16ce11",
      "model_variables": 22027,
      "model_constraints": 7518,
      "component_label_roundtrip": true,
      "model_description_sha256": "668a2b95049487db46505fbf36002cc16fdc0c151342e3c45d0418124a2c415b",
      "status": "NO_NEW_CONDITIONAL_DEGREE_CUTS_NOT_SOLVED",
      "seconds": 39.63281
    },
    {
      "C": 110,
      "shift": 20,
      "sink": 30,
      "core_id": 5,
      "mask": 0,
      "solver": "CP-SAT conditional residual degree support",
      "base": 16,
      "source_sha256": "94827afc443a6194c1537b9e1fcdfabdfad3443d34aaf6afedf885e6464b8102",
      "exact_upper_verified": false,
      "cap_full_replay": false,
      "full_problem_solved": false,
      "formal_exclusion": false,
      "initial_arcs": 8194,
      "retained_arcs": 3397,
      "eliminated_spans": 1833,
      "modular_eliminated_arcs": 1934,
      "pruning_sha256": "c25f45b5df9d58641ea5c457bc2c42d41bef8b7fd9c351cec613298c9ab3db2e",
      "conditional_hall_sha256": "0bdd8e9aae1130409bad4108e6d6bb638755e544978d0a67826bbcb4ef44e36e",
      "conditional_hall_rounds": [
        {
          "iteration": 1,
          "input_active_arcs": 3397,
          "output_active_arcs": 3216,
          "tested_rows": 20118,
          "rejected_rows": 0,
          "removed_arcs": 181
        },
        {
          "iteration": 2,
          "input_active_arcs": 3216,
          "output_active_arcs": 3216,
          "tested_rows": 20118,
          "rejected_rows": 0,
          "removed_arcs": 0
        }
      ],
      "pair_support_sha256": "cb9f705e8f824cb6d7639621d11574b50451f66dcea9c5dad30b28ea9ba130b2",
      "pair_cut_groups": 412,
      "pair_cut_literals": 200000,
      "pair_rounds": [
        {
          "iteration": 1,
          "input_active_arcs": 3216,
          "output_active_arcs": 3216,
          "tested_rows": 20118,
          "candidate_cut_groups": 19967,
          "candidate_cut_literals": 5714189,
          "rejected_rows": 0,
          "removed_arcs": 0
        }
      ],
      "arc_pair_cuts_sha256": "9e9ea4a596a8622a0567bceb802e090513dafa07b46882c4d885a414cc17dacc",
      "arc_pair_tested_rows": 20118,
      "arc_pair_candidates": 147760,
      "arc_pair_added": 147760,
      "conditional_modular_sha256": "a2a11fa9347d89635264324cc9ff45aec09d1af40bd1af4444efd58dddeaeb81",
      "conditional_modular_conditions": 3734,
      "conditional_modular_candidates": 3169,
      "conditional_modular_added": 3169,
      "conditional_modular_unary": 0,
      "conditional_degree_sha256": "8260a3342f42af2cf7ff3a01667f0a8d805333efe6dcd847e42147def71b4c71",
      "conditional_degree_conditions": 3216,
      "conditional_degree_candidates": 0,
      "conditional_degree_added": 0,
      "conditional_degree_unary": 0,
      "cycle_rejected_rows": 394,
      "channel_poles": 151,
      "channel_rows": 20118,
      "channel_sha256": "b792f4bef7acf15b3515707802482533e46beb0d92205a129bcc3e679a8028af",
      "fallback_poles": 38,
      "fixed_slots": 0,
      "residual_arcs": 3397,
      "residual_slots": 182,
      "poles": 189,
      "carry_variables": 0,
      "direct_poles": 38,
      "congruence_rows": 467,
      "closure_family_size": 8,
      "contracted_components": 96,
      "model_sha256": "dcbbc3281db83a69fb3dd2dcf7c39c425e602d603a62582a520ca71bd1ad7a39",
      "model_variables": 24014,
      "model_constraints": 8158,
      "component_label_roundtrip": true,
      "model_description_sha256": "2be5402328c7feaa4e058840a433aa7d607d40141e6694322ab0174e40ce286f",
      "status": "NO_NEW_CONDITIONAL_DEGREE_CUTS_NOT_SOLVED",
      "seconds": 45.481170395999996
    }
  ]
}

Next: Review conditional residual degree support receipts and exact model digests. If a physical cap exists, replay all 48 paths and Q orbit predicates, obtain the stock original checker and independent review. Otherwise consider iterated compatibility propagation or a distinct exact construction; no diagnostic solver status proves nonexistence.
