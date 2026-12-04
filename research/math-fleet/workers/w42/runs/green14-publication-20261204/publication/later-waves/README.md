# Green14 dependency publication preparation

The constructor selects exact archived Lean sources for waves three through six. It emits local Git objects and a full-path PR table for the selected reductions and proofs. It reads the frozen 73-row retry manifest, recovery graph and separate hosted checker receipts. It performs no remote reads or writes.

| Wave | Minimal immediate parent reduction receipts | New reductions | New proofs |
| ---: | --- | ---: | ---: |
| 3 | 11235, 11238, 11243, 11248 | 5 | 18 |
| 4 | 11242, 11246 | 2 | 6 |
| 5 | 11241 | 1 | 3 |
| 6 | 11240 | 1 | 4 |

Run on a fetched, exact canonical commit. The archive checkout must contain the original signed retry manifest and the archived source and verdict paths. Use a checked-out math-work W42 run to read its immutable verdict files from Git. The raw artifact ZIPs must be materialized in the run checkout.

```sh
python3 -I prepare.py 3 "$canonical_sha" \
  --canonical-repo /work/open-math-agents.git \
  --archive-checkout /work/math-work \
  --run-dir /work/math-work/research/math-fleet/workers/w42/runs/green14-publication-20261204 \
  --output /work/green14-wave3-candidate
```

Use repeated `--group RECEIPT` options to prepare particular reduction groups. Use `--hold RECEIPT` or `--hold REGISTERED.TARGET` for current foreign ownership, prior filing priority, or a separately verified positive ledger closure through another reduction. Matching respects complete dot-delimited components. An actual canonical proof blob suppresses the covered target and its descendants. A queued receipt or a PR supplies no canonical proof blob. A reduction already present at the expected blob enables its remaining proof files. A different reduction blob holds all children that depend on it. Sibling groups can still advance. An independently checked reduction and each checked child proof can advance while a sibling proof awaits its fresh audit. A proof still needs its actual parent at the exact blob, already canonical or included with its own fresh acceptance. Positive closure of a reduction target separately requires all its hypotheses. A run without eligible files produces a plan and no PR body.

`plan.json` records the exact post-selection diff, precise immediate and transitive prerequisites, suppressed and held paths, original provenance, hashed raw artifacts and hosted job links. The W10 proof receipt 11229 additionally carries its original worker handoff. Recheck its active owner and all live priorities at filing. Review the actual current canonical base and pull request state before a human or authorized publisher posts.

The candidate's local objects are in `objects.git`. Local commits carry a dry-run identity. An authorized publisher can use the exact resulting tree and observed sole parent with the normal publication identity. Its other canonical objects come from the read-only `--canonical-repo` object database. The local commit has the observed canonical commit as its sole parent in actual mode. `--simulate` adds missing historical reduction prerequisites to a hypothetical local parent and previews all unsuppressed source rows, including rows whose fresh check is pending. Preview objects are solely for inspecting the prospective diff.

The `preview/waveN/plan.json` and `pr-body.md` files capture the available check results on their recorded canonical snapshot. Regenerate from fresh inputs for an actual filing. The optional `exercise.py` uses isolated local fixtures for empty routes, subset holds, occupied targets, changed prerequisite blobs and similar-prefix siblings. Its fixture commits carry no upstream acceptance.
