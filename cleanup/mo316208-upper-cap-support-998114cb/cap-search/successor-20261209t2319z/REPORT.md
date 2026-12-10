# Compatible complete-pole row support and conditional Hall

Pinned predecessor 8af1d5d004909fa21b0b266fa4f7196eb2207a45 has two UNKNOWN instances identical to the preceding models. Select a complete row R. At another enumerated pole T, a chosen arc e must occur in some row of T disjoint from the occupied degree slots of R. If all rows containing e intersect those slots, R implies e is off. Exact bitset support computes this necessary condition without excluding fallback poles. Remove those arcs from the residual bipartite graph, reject R only if its residual graph has no perfect matching, and repeat twice. Add a bounded set of redundant explicit row-to-arc implications; unchanged serialized model hashes are never solved again. Exhaustive small catalogue and cover controls run before the construction. The original exact pole constraints and physical circuit cuts remain unchanged. No formal exclusion is asserted.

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
      "source_sha256": "842260aebf799073b76749d128ce0959861ed8b99f79619dfadf183b5da8405d",
      "exact_upper_verified": false,
      "cap_full_replay": false,
      "full_problem_solved": false,
      "formal_exclusion": false,
      "failure_stage": "build",
      "error": "TypeError: 'set' object is not callable",
      "seconds": 0.07985494000000415
    },
    {
      "C": 110,
      "shift": 20,
      "sink": 30,
      "core_id": 5,
      "mask": 0,
      "solver": "CP-SAT compatible-row support with conditional Hall and explicit row-to-arc implications",
      "base": 16,
      "source_sha256": "842260aebf799073b76749d128ce0959861ed8b99f79619dfadf183b5da8405d",
      "exact_upper_verified": false,
      "cap_full_replay": false,
      "full_problem_solved": false,
      "formal_exclusion": false,
      "failure_stage": "build",
      "error": "TypeError: 'set' object is not callable",
      "seconds": 0.09102028499999903
    }
  ]
}

Next: Review actual compatible-row support cuts and model digests, including unrestricted fallback. If a physical cap exists, replay all 48 paths and Q orbit predicates, obtain the stock original checker and independent review. Otherwise choose a genuinely different construction; no diagnostic solver status proves nonexistence.
