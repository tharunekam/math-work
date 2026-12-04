# Reproducing the Green14 H2 alternatives

Use Python 3.12 and a checkout containing the W42 research packet. The original packet was committed in `tharunekam/math-work` at `bd8e58dd040a545456e78f3803dc567e17878133`. The wrapper needs the following paths under `research/math-fleet/workers/w42/runs/green14-publication-20261204/direct-h2`.

- `submission.lean`
- `inputs/manifest.json`
- `inputs/11177.lean`, `inputs/11178.lean`, `inputs/11179.lean`, `inputs/11180.lean`, and `inputs/11232.lean`

Place `reproduce_h2.py` beside `profile_h2.py`, `optimize_h2.py`, and `specialize_decode.py`, or pass the generator directory with `--scripts`. From the repository root, set `generator_dir` to that directory and run the command below.

```sh
python3 -I "$generator_dir/reproduce_h2.py" \
  --packet research/math-fleet/workers/w42/runs/green14-publication-20261204/direct-h2 \
  --out reproduced-green14-h2
```

The wrapper verifies the source, manifest, five numbered inputs and all three generator hashes, stages the expected names in a temporary directory, then runs the profiler, selector generator, and decoder generator in order. It regenerates four per-heap profiles for heaps 9, 21, 45 and 46 and their summary. Each must match its archived SHA-256. The output also contains both equivalence reports and three proof variants.

| Output directory | Variant | SHA-256 of the regenerated proof |
|---|---|---|
| `alternative` | Row selection and H2 hints | `254f6ba448e5e791b88523ce37e2a6e5bdd0afd79097bb4b9cb128fdc4032260` |
| `decode-only` | Point and row decoding | `6e010f7a7f93586a94adfdc547f58ab0d35294c1904cae2c39470b390340e068` |
| `selector-and-decode` | Combined H2 alternative | `c52c314e84d8184e2d7982e3eed20b409975c3652c0ee536cd00cfc6064dc22b` |

This reproduces the bounded finite-search profile and generator outputs. A fresh official Lean check is a separate operation.
