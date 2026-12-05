# Independent replay of the W135 certificates

From the repository root, run the following command with Python 3. It reads the four exact Lean proof files, checks their SHA-256 digests against the worker manifest, verifies that the fixed signs generate each selected geometric premise, and replays each learned clause through the final contradiction.

```sh
python3 -I research/math-fleet/workers/w135/repro/verify_numeric.py research/math-fleet/workers/w135
```

`replayed.jsonl` records the four matching outputs for the sources in commit `8f8d6dcbc4c00370478ad8a2533ca456d6c334b1`. The GitHub Actions run checks the type and axioms of each submission using the upstream Lean checker. [Official workflow run](https://github.com/tharunekam/math-work/actions/runs/47502291484)

The `--include-fallbacks` option additionally replays the two ordered alternatives in `fallback/ordered/`. Their manifest records each source digest, local lint result, and submission status. `ordered-replayed.jsonl` contains the matching independent results for those alternatives.
