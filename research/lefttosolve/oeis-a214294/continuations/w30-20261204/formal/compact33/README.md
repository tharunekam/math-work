# Side-33 compact replay pilot

The unrestricted geometry uses a 33 by 33 board, 3,844 oriented placements and 1,089 cells. Removing placements from a hypothetical packing of size at least 215 gives an exact 215-packing with 14 holes. An upper bound of 214 would contradict the registered statement. The Lean interfaces retain the required finite refutations as explicit hypotheses.

The W10 unrestricted Sinz counter has 14 stages per full-board cell. The q2552/p00 generator allocates independent counters of widths 2, 5, 5 and 2 in the four quadrants and fixes the NW and SE hole pairs. The two valuations are separate in `Compact33.lean`. The branch theorem requires physical soundness of its initial clauses, a successful replay of every reachable addition and a final empty clause. The source includes an actual reachable nonterminal derivation, 213590, with three physically identified input clauses. Its two conflict rows and one cover row use original DIMACS IDs. The range and input identities are submitted to ordinary `decide +kernel`.

## Measured terminal certificate

The checked p00 certificate contains 14,501 reachable RUP additions. The W10 exporter emits 517,165 bytes of learned-clause Lean source and 2,926,479 bytes of hint-table Lean source, for 3,443,644 bytes before the checker, physical inputs or theorem. The 524,288-byte submission limit is therefore already exceeded. The exporter emits another 425,262 bytes for range checks. A submission-sized terminal file and its compilation time are unavailable for this representation. The short pilot checks one nonterminal addition and its physical inputs.

Run `python measure_p00.py <artifact-15877508811.zip> <W10-lean/export.py>` with Python 3.11 or later and assertions enabled. The script binds the ZIP, CNF, proof and exporter by digest. It follows the terminal dependency graph, merges byte-identical input rows and replays each reachable RUP addition before measuring the emitted tables. Its JSON output is in `p00-size.json`.

[Original W10 source](https://github.com/tharunekam/math-work/tree/baff14066af3401d231f9ac785a589d1e6b4abf1/research/math-fleet/workers/w10/runs/20261203T2340Z-completion) · [p00 result artifact](https://github.com/tharunekam/math-work/actions/runs/47403456556/artifacts/15877508811)
