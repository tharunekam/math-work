# Empirical boundary backbone audit

The 2,000 verified profiles never selected shared tile IDs 4, 37, or 184.
No shared tile was always selected. Each candidate was tested against the
complete augmented northwest three-hole CNF, with no profile-blocking clauses.

* `[-4]` is supported by UNSAT under assumption `[4]` on both CaDiCaL300 and
  MiniSat22. The tile is `(0,15,2,2)` in row/column/offset notation.
* `[-184]` is supported by UNSAT under assumption `[184]` on both engines.
  The tile is `(15,0,2,2)`.
* `[-37]` is false: a SAT model selects tile `(3,15,0,0)` with catalog pattern
  75. Its full model and independently checked geometry are retained in
  `counterexamples.jsonl.gz`.

The audit finished in 0.73 seconds total wall time. Each solver call had a
20,000-conflict bound and the process had an outer 120-second bound. No
assumptions were promoted to consequences merely because of sample frequency.

`ready-units.jsonl` contains the two usable clauses, each tied to augmented
CNF SHA-256 `31abe055e18e836e345b96f9565524d070d56e28a42b625aadefa508c1d28fe4`.
Their scope is exactly three catalogued NW holes with globally disjoint full
shared footprints. They can aid the matching C3333X3 search; using them in a
general hole-budget model requires a corresponding guard or further proof.
No formal certificate or full-root acceptance is claimed.
