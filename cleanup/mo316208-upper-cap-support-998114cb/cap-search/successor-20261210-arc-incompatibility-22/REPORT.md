# Compress complete-row compatibility into physical arc conflicts

Pinned predecessor 259a8a8a0963feec60224e9d2950fbce3410800f has two UNKNOWN solver receipts (C106 and C110), no positive cap. For an arc i in a fully enumerated pole S, every feasible cap selects some surviving complete row R containing i. Define B(R) as all arcs occupying a degree slot of R, together with any arc at another complete pole which occurs in no row disjoint from R. Thus any j at another pole in the intersection of B(R) over rows R containing i is incompatible with i. Retain only cross-pole pairs that do not already share a degree slot, deduplicate symmetric pairs, and emit grouped Boolean implications i => not j. A fallback pole contributes no catalogue-based restriction: only its arc degree slots can be incompatible with a complete row. All original exact pole and physical circuit constraints stay in place. Test the full untruncated pair relation against independent row-pair enumeration and feasible synthetic covers. Budgeting redundant cuts cannot eliminate a solution. Previous exact model hashes are not solved again. No formal exclusion is asserted.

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
      "solver": "CP-SAT conditional row support plus compressed arc-pair incompatibilities",
      "base": 16,
      "source_sha256": "fc2145ae9948cd0f9998787a87362fb4fec4430965134ded75d88231863cdb05",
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
      "model_sha256": "96e72f75f9f37a8e84b1809ebd6ad8b15da9d26673cef373b847ff99c51199b9",
      "model_variables": 22027,
      "model_constraints": 7050,
      "component_label_roundtrip": true,
      "model_description_sha256": "668a2b95049487db46505fbf36002cc16fdc0c151342e3c45d0418124a2c415b",
      "status": "UNKNOWN",
      "solver_seconds": 180.762349715,
      "branches": 6525,
      "conflicts": 31,
      "solver_response": "CpSolverResponse summary:\nstatus: UNKNOWN\nobjective: 0\nbest_bound: 0\nintegers: 21414\nbooleans: 20937\nconflicts: 31\nbranches: 6525\npropagations: 20868310\ninteger_propagations: 21117314\nrestarts: 0\nlp_iterations: 20186\nwalltime: 180.762\nusertime: 180.762\ndeterministic_time: 832.012\ngap_integral: 0\n",
      "seconds": 210.52424551000001
    },
    {
      "C": 110,
      "shift": 20,
      "sink": 30,
      "core_id": 5,
      "mask": 0,
      "solver": "CP-SAT conditional row support plus compressed arc-pair incompatibilities",
      "base": 16,
      "source_sha256": "fc2145ae9948cd0f9998787a87362fb4fec4430965134ded75d88231863cdb05",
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
      "model_sha256": "00824fcbec31cbf1f4515916e295e8817399f6bf80b07509688744d26fd8d566",
      "model_variables": 24014,
      "model_constraints": 7664,
      "component_label_roundtrip": true,
      "model_description_sha256": "2be5402328c7feaa4e058840a433aa7d607d40141e6694322ab0174e40ce286f",
      "status": "UNKNOWN",
      "solver_seconds": 180.04580281100002,
      "branches": 457929,
      "conflicts": 1492,
      "solver_response": "CpSolverResponse summary:\nstatus: UNKNOWN\nobjective: 0\nbest_bound: 0\nintegers: 3552\nbooleans: 22899\nconflicts: 1492\nbranches: 457929\npropagations: 85773024\ninteger_propagations: 6658935\nrestarts: 18\nlp_iterations: 394411\nwalltime: 180.046\nusertime: 180.046\ndeterministic_time: 824.441\ngap_integral: 0\n",
      "seconds": 213.80597628699996
    }
  ]
}

Next: Review actual arc-pair incompatibilities and solver/model receipts. If a physical cap exists, replay all 48 paths and Q orbit predicates, obtain the stock original checker and independent review. Otherwise consider conditional modular support at fallback poles or a distinct construction; no diagnostic solver status proves nonexistence.
