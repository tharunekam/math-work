# Check vertex-deletion phase choices on the W140 core

The five recorded traces prove the original W140 DIMACS formula using ordinary positive-LRAT inferences. They use the model of the instance with one vertex deleted only to choose SAT variable signs. The independent C checker validates the resulting refutations against the full original instance.

The smallest of these alternatives had 197,512 antecedents; the existing seed-18 trace used 193,113. The baseline trace therefore remains the working certificate. The summary records the digest and size of every verified alternative. Intermediate proof streams live in anonymous Linux memory files to limit temporary disk usage.

Use the archived `core-17.json` and the W93 replay, W140 DIMACS, drat-trim verifier and W134 single-literal implications specified in the main certificate README. From this directory use the command below for the best alternative. The other trials use the model listed in their filename, with `--internal-probe` only for the filename lacking the `plain-` prefix.

```bash
python replay_phase.py "$CNF" "$AUGMENTED" "$IMPLICATIONS" core-17.json \
  ../../deletion-models.json "$CADICAL" "$W93/cert/replay.py" "$LRAT_CHECK" \
  refutation.lrat.gz --model 2 --seed 187
```
