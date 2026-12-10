# Conditional modular support at fallback poles

Pinned predecessor 9d065bd2da7b0c384dc15b31ba7addd64dec0353 produced two UNKNOWN receipts and no cap. Given selected arc i, remove incompatible degree-slot, reversal and complete-row-conflict arcs at a fallback pole. If i is in that pole, remove its unsigned span group and subtract its exact signed weight from the zero target. Otherwise the target is zero. Each unsigned span group permits at most one orientation, so optional group choices are a relaxation. Prefix/suffix bitsets compute exact conditional residue support. Unreachable target forbids i; unsupported j forbids their joint selection. Sequential removals across moduli are valid by induction. Keep every original exact equality, degree condition and circuit constraint. Test all internal triggers and at most 60 ranked external triggers per pole; the 100000 pair budget only omits cuts. No new cuts or repeated model means no solve. The controls and actual receipts preserve provenance. No diagnostic solver status establishes formal exclusion.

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
      "solver": "CP-SAT conditional modular support at fallback poles",
      "base": 16,
      "source_sha256": "d291f0334a16090a9f9f430d6864d10927ce9371caacc07ae37bb1390c37f691",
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
      "status": "UNKNOWN",
      "solver_seconds": 180.042069633,
      "branches": 426874,
      "conflicts": 10543,
      "solver_response": "CpSolverResponse summary:\nstatus: UNKNOWN\nobjective: 0\nbest_bound: 0\nintegers: 3137\nbooleans: 20933\nconflicts: 10543\nbranches: 426874\npropagations: 40480286\ninteger_propagations: 4864991\nrestarts: 2\nlp_iterations: 1029486\nwalltime: 180.042\nusertime: 180.042\ndeterministic_time: 1079.35\ngap_integral: 0\n",
      "seconds": 205.91772463
    },
    {
      "C": 110,
      "shift": 20,
      "sink": 30,
      "core_id": 5,
      "mask": 0,
      "solver": "CP-SAT conditional modular support at fallback poles",
      "base": 16,
      "source_sha256": "d291f0334a16090a9f9f430d6864d10927ce9371caacc07ae37bb1390c37f691",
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
      "status": "UNKNOWN",
      "solver_seconds": 180.045373985,
      "branches": 6619,
      "conflicts": 19,
      "solver_response": "CpSolverResponse summary:\nstatus: UNKNOWN\nobjective: 0\nbest_bound: 0\nintegers: 23457\nbooleans: 22897\nconflicts: 19\nbranches: 6619\npropagations: 20907235\ninteger_propagations: 21176730\nrestarts: 0\nlp_iterations: 26479\nwalltime: 180.045\nusertime: 180.045\ndeterministic_time: 1102.89\ngap_integral: 0\n",
      "seconds": 210.156633004
    }
  ]
}

Next: Review conditional modular cut receipts and exact model digests. If a physical cap exists, replay all 48 paths and Q orbit predicates, obtain the stock original checker and independent review. Otherwise consider stronger conditional residual propagation or a distinct exact construction; no diagnostic solver status proves nonexistence.
