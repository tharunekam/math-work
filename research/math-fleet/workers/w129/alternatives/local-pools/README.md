# Local clause matrices for Erdős 107 H4

Candidate.lean is a 518,077-byte standalone source for the exact upstream H4 theorem. It partitions 10,003 learned clauses into 53 consecutive groups of at most 192. Each group stores the union of the antecedents used by its clauses as a strictly increasing Elias–Fano list. A binary search limits the local matrix to globally earlier clauses at each step. Bit-parallel unit propagation predicts an ordered chain of clause IDs. The proof checks those IDs with the existing sound W93 RUP verifier.

The retained database has 7,039 geometric clauses. The groups contain an average of 1,550 antecedent IDs, with a maximum of 1,956. The independent source reader decoded every pool and literal table, recovered 1,252,752 ordered antecedents, and emitted positive LRAT. The C checker accepted this trace against the original 1,040-variable, 35,751-clause geometry. The stock linter accepted the target and prerequisite at upstream commit `29235e86dcf6e605322549728cd4d97359153c25`. The official Lean kernel verdict is pending.

## Reproduce

Run these commands from `research/math-fleet/workers/w129` with Python 3, a C compiler and marijnheule/drat-trim at `2e3b2dc0ecf938addbd779d42877b6ed69d9a985`. Set `DRAT_TRIM` and `LRAT_CHECK` to the absolute paths of its two compiled executables.

```sh
run=$(mktemp -d)
alt=alternatives/local-pools
base64 -d cert/H4.lrat.gz.b64 > "$run/seed.lrat.gz"
python3 cert/geometric_cnf.py > "$run/original.cnf"
python3 accelerator/reduce_lrat.py "$run/seed.lrat.gz" "$run/reduced.lrat" \
  --drat-trim "$DRAT_TRIM" --lrat-check "$LRAT_CHECK"
python3 "$alt/strengthen.py" "$run/reduced.lrat" "$run/strength.lrat"
python3 "$alt/build.py" "$run/strength.lrat" "$run/Candidate.lean" "$run/build.json"
cmp "$alt/Candidate.lean" "$run/Candidate.lean"
python3 "$alt/audit.py" "$run/Candidate.lean" "$run/original.cnf" "$LRAT_CHECK" "$run/source-replay.json"
```

The source SHA-256 is `b0efbd57c6b64a0ce2bed3c3988d95f5a80e2fdd16729e7a62ed882ee80084d0`. The generated LRAT SHA-256 is `88c7ee706d6c98ed9f8065f05bafbd8e7b27f506d8dc1f88270d5cbd4ceffaa4`. The checked source is 6,211 bytes below the 524,288-byte upstream limit.

## Resolution experiment

The independent experiment uses the original seed-23 LRAT. Walking backward from each conflict resolves precisely the needed unit parents. After pruning unreachable rows, the result has 9,540 geometric clauses, 11,470 learned clauses and 322,172 resolution steps. Every learned clause can also be recovered as the signed variables that appear in one polarity among its antecedents. The separate checker compares those predictions to the ordered resolution results and verifies them with batched local unit propagation. The complete ordered parent stream occupies 484,227 bytes after gzip, before encoding a legal Lean representation. This experiment explains why the candidate retains learned literals and reconstructs hints from local pools.

```sh
python3 "$alt/resolution_chains.py" "$run/seed.lrat.gz" "$run/resolution.json.gz"
python3 "$alt/resolution_replay.py" "$run/resolution.json.gz" "$run/original.cnf" "$LRAT_CHECK" "$run/resolution-replay.json"
python3 "$alt/resolution_unordered.py" "$run/resolution.json.gz" "$run/resolution-unordered.json"
```
