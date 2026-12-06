# Frozen catalogue replay: C106 core5

Pinned input 7d2d6bf871aeb876d803bfc9dc009268d0a16ede. Exact hash-checked decompression of the existing DLX packet. New search order prefers larger or rarity-weighted rows, with exact cycle-aware MRV when support is small. Independent validation checks physical selected edges, signed rational residues, slot uniqueness, component mapping, and acyclicity for full or best partial covers. Original catalogue enumeration remains incomplete; solver outcomes do not prove the full theorem or its negation.

[
  {
    "seed": 316208,
    "exit_code": 0,
    "elapsed": 155.01081634,
    "rows": 1136550,
    "all_poles_complete": false,
    "exact_upper_verified": false,
    "cap_full_replay": false,
    "formal_exclusion": false,
    "packet_sha256": "d2dc360938525c6f90deb09d680c16a22331318378a3f1262d2fc4ba40186784",
    "variant_sha256": "edfc72d202da96284251345d23133e66bfaa92f613d76d137633f5d787e2a665",
    "binary_sha256": "6499b70efcf7448f5ddaa06054637e3b6043be1c1da14e71c338b5bee0a4ecec",
    "status": "BUDGET",
    "search": {
      "status": "BUDGET",
      "nodes": 2334878,
      "row_trials": 2483848,
      "cycle_rejects": 148970,
      "max_depth": 13,
      "seconds": 151.604,
      "row_ids": [],
      "best_covered": 110,
      "best_ids": [
        684024,
        1342,
        734,
        75,
        758,
        735,
        13,
        21,
        4242,
        338406
      ]
    },
    "independently_replayed_slots": 110
  },
  {
    "seed": 316209,
    "exit_code": 0,
    "elapsed": 154.15260944500002,
    "rows": 1136550,
    "all_poles_complete": false,
    "exact_upper_verified": false,
    "cap_full_replay": false,
    "formal_exclusion": false,
    "packet_sha256": "d2dc360938525c6f90deb09d680c16a22331318378a3f1262d2fc4ba40186784",
    "variant_sha256": "edfc72d202da96284251345d23133e66bfaa92f613d76d137633f5d787e2a665",
    "binary_sha256": "6499b70efcf7448f5ddaa06054637e3b6043be1c1da14e71c338b5bee0a4ecec",
    "status": "BUDGET",
    "search": {
      "status": "BUDGET",
      "nodes": 2008695,
      "row_trials": 2136481,
      "cycle_rejects": 127786,
      "max_depth": 12,
      "seconds": 150.722,
      "row_ids": [],
      "best_covered": 110,
      "best_ids": [
        684024,
        1342,
        734,
        75,
        758,
        735,
        13,
        21,
        4242,
        338406
      ]
    },
    "independently_replayed_slots": 110
  }
]

Next: Reuse the saved C106 core5 catalogue rather than regenerate it. Compare cycle-aware MRV and larger-row or rarity-weighted row orders. Preserve best independently replayed partials. A complete cap still requires full original Lean checker and independent review; no exclusion follows from budget or truncated poles.
