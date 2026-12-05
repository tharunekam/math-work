# Complete raw-cube replay for Green14 p = 118

All 924 ancestral states of the 218-position board at p = 118 were recovered from W04's archived candidate. The upper state tree, every forced edge, the arithmetic progression indexing and all links to the 924 residuals were verified by W04's independent source replay. A fresh generator refutes each residual by branching on the highest point of the first shortest remaining blue progression. It omits all forced moves from the emitted decision transcripts.

A second C++ implementation verifies the full binary tree shape, reconstructs its two children at every decision, and creates the raw terminal inputs directly from the 12 original board literals, each residual's explicit path and the decision transcript. It checks each terminal without taking propagated colors from the generator. It works on 256 lanes at a time, enumerating every red 3-progression and every blue 15-progression, iterating until all compatible lane masks vanish.

| Quantity | Exact count |
| --- | ---: |
| Outer residuals | 924 |
| Binary split nodes | 6,596,178 |
| Terminal cubes | 6,597,102 |
| Forced moves in the generating search | 16,030,315 |
| Maximum generating depth | 38 |
| Maximum simultaneous sweeps in the independent replay | 13 |
| Surviving terminal cubes | 0 |

The source-bound per-residual receipt is 27,143 bytes, SHA-256 `887b70d9ac5be3d5c0b20382a2eb88176a9312f083a4da1bbc8c448989194a06`. The SHA-256 over the ordered index of all 924 transcript digests is `2637eb4e53aa3669185a6e509192df4e341180034f1ee5d4642200d3127dd305`. The two independent native executions both exited 0. The counts can be rebuilt from the immutable source, so the individual large traces need not be checked into Git.

The earlier W04 work already had a full SAT refutation and an independent direct search audit. This replay completes the terminal-cube calculation from raw pins for all 924 residuals and gives a reproducible input bound for the formal checker. The native evidence does not discharge the full target in Lean. The new binary branch-cover theorem and propagation theorem have separate kernel receipts. The single 112-cube concrete Lean test is tracked by workflow 47512304112.

## Reproduction

Use a checked-out W104 package plus these W04 files at commit `8f5b6503f8af31609951af0518e069a684882a9a`. The root of the W04 paths is `research/math-fleet/workers/w04/runs/`.

| Source | Local name |
| --- | --- |
| `20261201T2227Z-h4-balanced-full-check/candidate.lean` | `upstream/original-board.lean` |
| `20261203T0708Z-green14-h4-check/independent-leaf-replay/replay.py` | `upstream/state_replay.py` |
| `20261203T0708Z-green14-h4-check/native-alternatives-v1/heuristic-text.json`, exact string at `files["heuristic-diagnostic/search.cpp"]` | `upstream/search.cpp` |

The companion workflow verifies the three exact SHA-256 digests before compilation. Run the following from this package on an x86-64-v3 host.

```sh
python3 recover_states.py "$run_dir"
g++ -O3 -std=c++20 -march=x86-64-v3 export_traces.cpp -o "$run_dir/export"
g++ -O3 -std=c++20 -march=x86-64-v3 verify_cubes.cpp -o "$run_dir/verify"
"$run_dir/export" "$run_dir/traces" < "$run_dir/states.txt" > "$run_dir/lane-counts.txt"
"$run_dir/verify" "$run_dir/traces" < "$run_dir/raw-pins.txt" > "$run_dir/vector-replay.txt"
python3 summarize_all.py "$run_dir"
```
