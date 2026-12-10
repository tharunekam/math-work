# Compatible complete-pole row support and conditional Hall

Pinned predecessor 536fa4d5cab21f4fe615ddef1735896dd949a043 records two build failures before solver execution: the pair-support synthetic test rebound the module-level modular helper name to a set. Rename the helper and the synthetic local set separately, and execute a real modular-prune regression after all controls. The earlier generation 19 UNKNOWN instances remain unchanged and are not rerun.  Select a complete row R. At another enumerated pole T, a chosen arc e must occur in some row of T disjoint from the occupied degree slots of R. If all rows containing e intersect those slots, R implies e is off. Exact bitset support computes this necessary condition without excluding fallback poles. Remove those arcs from the residual bipartite graph, reject R only if its residual graph has no perfect matching, and repeat twice. Add a bounded set of redundant explicit row-to-arc implications; unchanged serialized model hashes are never solved again. Exhaustive small catalogue and cover controls run before the construction. The original exact pole constraints and physical circuit cuts remain unchanged. No formal exclusion is asserted.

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
      "solver": "CP-SAT compatible-row support with conditional Hall and explicit row-to-arc implications",
      "base": 16,
      "source_sha256": "9cb1369396ae9b833231fbf50da7288c706936554d33a09870d105af072a5c8b",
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
      "model_sha256": "fd55bac8f17552b937d8209371d7b56d30210e7a6af8b0ad5a2c9dab9645df87",
      "model_variables": 22027,
      "model_constraints": 4159,
      "component_label_roundtrip": true,
      "model_description_sha256": "668a2b95049487db46505fbf36002cc16fdc0c151342e3c45d0418124a2c415b",
      "status": "UNKNOWN",
      "solver_seconds": 180.224955252,
      "branches": 473409,
      "conflicts": 2272,
      "solver_response": "CpSolverResponse summary:\nstatus: UNKNOWN\nobjective: 0\nbest_bound: 0\nintegers: 3223\nbooleans: 21021\nconflicts: 2272\nbranches: 473409\npropagations: 96210888\ninteger_propagations: 7455086\nrestarts: 23\nlp_iterations: 523758\nwalltime: 180.225\nusertime: 180.225\ndeterministic_time: 827.719\ngap_integral: 0\n",
      "seconds": 196.19636305199998
    },
    {
      "C": 110,
      "shift": 20,
      "sink": 30,
      "core_id": 5,
      "mask": 0,
      "solver": "CP-SAT compatible-row support with conditional Hall and explicit row-to-arc implications",
      "base": 16,
      "source_sha256": "9cb1369396ae9b833231fbf50da7288c706936554d33a09870d105af072a5c8b",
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
      "model_sha256": "aa7d95e2eaf6b2ca34c6dd40735f8bfe4d2d6199222d487efdc074b5e7f2fb5a",
      "model_variables": 24014,
      "model_constraints": 4480,
      "component_label_roundtrip": true,
      "model_description_sha256": "2be5402328c7feaa4e058840a433aa7d607d40141e6694322ab0174e40ce286f",
      "status": "UNKNOWN",
      "solver_seconds": 183.641778883,
      "branches": 432475,
      "conflicts": 3962,
      "solver_response": "CpSolverResponse summary:\nstatus: UNKNOWN\nobjective: 0\nbest_bound: 0\nintegers: 3639\nbooleans: 22987\nconflicts: 3962\nbranches: 432475\npropagations: 40996820\ninteger_propagations: 3955178\nrestarts: 7\nlp_iterations: 659406\nwalltime: 183.642\nusertime: 183.642\ndeterministic_time: 940.419\ngap_integral: 0\n",
      "seconds": 201.80293816
    }
  ]
}

Next: Review actual compatible-row support cuts and model digests, including unrestricted fallback. If a physical cap exists, replay all 48 paths and Q orbit predicates, obtain the stock original checker and independent review. Otherwise choose a genuinely different construction; no diagnostic solver status proves nonexistence.
