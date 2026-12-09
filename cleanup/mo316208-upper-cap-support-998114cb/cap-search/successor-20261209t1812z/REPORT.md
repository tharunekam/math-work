# Conditional residual Hall screening of complete neutral rows

Pinned predecessor 9cd0ed5462dd6853671ce4855b67cdb3f4d47cd2 contains two actual UNKNOWN row-degree exact-cover models. Reconciled each receipt and frozen model, pruning, channel and source hash. For each complete neutral row, delete its occupied tail and head slots and every other arc of that pole. Every extension to a complete cap gives a perfect matching on this residual bipartite graph. A failed matching therefore rejects that row. Iterate the surviving row support twice without restricting oversized fallback catalogues. Exact integer and physical circuit constraints are preserved. Independent small controls compare maximum matching with exhaustive residual permutations; actual row rejection lists and arc support changes are archived. Retired W09 and earlier support hosts are fenced by absence of their refs, exact terminal successful workflow receipts, and unchanged parent checkpoint; any new ref or live run blocks claim. No formal exclusion is asserted.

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
      "solver": "CP-SAT conditional Hall screened row degree exact cover with unrestricted exact fallback",
      "base": 16,
      "source_sha256": "13be810c2f98b54e2522cdcce0b129869301dfb1615d37e74f833555c41dee77",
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
      "model_sha256": "45d580b681e0fc455dd2cbde9e845d90836e1fbd90ef7fc3c6cdb21240ccefa9",
      "model_variables": 22027,
      "model_constraints": 3756,
      "component_label_roundtrip": true,
      "model_description_sha256": "668a2b95049487db46505fbf36002cc16fdc0c151342e3c45d0418124a2c415b",
      "status": "UNKNOWN",
      "solver_seconds": 180.036837007,
      "branches": 459646,
      "conflicts": 1927,
      "solver_response": "CpSolverResponse summary:\nstatus: UNKNOWN\nobjective: 0\nbest_bound: 0\nintegers: 21498\nbooleans: 21020\nconflicts: 1927\nbranches: 459646\npropagations: 92688991\ninteger_propagations: 93421580\nrestarts: 13\nlp_iterations: 61489\nwalltime: 180.037\nusertime: 180.037\ndeterministic_time: 724.117\ngap_integral: 0\n",
      "seconds": 189.738612977
    },
    {
      "C": 110,
      "shift": 20,
      "sink": 30,
      "core_id": 5,
      "mask": 0,
      "solver": "CP-SAT conditional Hall screened row degree exact cover with unrestricted exact fallback",
      "base": 16,
      "source_sha256": "13be810c2f98b54e2522cdcce0b129869301dfb1615d37e74f833555c41dee77",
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
      "model_sha256": "35ba882df364fac7ec8e14698bc9fe40dec3b854dfd8573508b1961ebd1a1243",
      "model_variables": 24014,
      "model_constraints": 4068,
      "component_label_roundtrip": true,
      "model_description_sha256": "2be5402328c7feaa4e058840a433aa7d607d40141e6694322ab0174e40ce286f",
      "status": "UNKNOWN",
      "solver_seconds": 180.029527828,
      "branches": 440234,
      "conflicts": 549,
      "solver_response": "CpSolverResponse summary:\nstatus: UNKNOWN\nobjective: 0\nbest_bound: 0\nintegers: 23544\nbooleans: 22985\nconflicts: 549\nbranches: 440234\npropagations: 75515770\ninteger_propagations: 76669509\nrestarts: 4\nlp_iterations: 55236\nwalltime: 180.03\nusertime: 180.03\ndeterministic_time: 693.993\ngap_integral: 0\n",
      "seconds": 191.018029663
    }
  ]
}

Next: Review actual conditional Hall row-support and unrestricted fallback receipts. For a physical cap, independently replay the 48 paths and Q orbit predicates, obtain the stock original checker and independent review. If no cap, use a different construction; no formal exclusion follows from UNKNOWN or diagnostic INFEASIBLE.
