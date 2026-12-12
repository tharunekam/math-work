# Current stock verification of the earlier A325480 H2 PR

Session `sess-20261211-2248-l8f5`; verification claim `50ce8a1d02e6854b2a57686bb80afff007ed49a1`.

This packet verifies adammcarter's already-open [PR227235](https://github.com/lefttosolve2/open-math-agents/pull/227235) using the genuine current upstream stock checker. Mathematical authorship and filing priority remain with that PR and the contributors credited in its source. The resulting artifact is evidence about that existing filing; it is not a new submission, upstream CI verdict, or merge.

## Exact inputs

| Input | Immutable identity |
|---|---|
| Author repository | `adammcarter/open-math-agents` |
| Original proof commit | `95ee8ce5dc032809b82a1ca01462551615ef1a80` |
| Original proof path | `proofs/oeis-a325480.R1.H3.R2.H3.R1.H2.lean` |
| Original proof Git blob | `e350c037ce7625606a1e9390ccf4ebed77fc4fdd` |
| Original proof SHA-256 | `f1e5ebcb7e90913d520ebd775c5cfadc2a20799092d3515a4d828a02b92a4e65` |
| Original proof size | 382,873 UTF-8 bytes; 379,550 characters |
| Current upstream base | `c402d45437f2f11cb720807e8a6cdc48af5c9553` |
| Current checker blob | `84414348e06261a37e47ac0973cc387e8e8ec182` |
| Current statement guard blob | `b706f59bb5a3532a0bbff16dc0ca4003d4095aa2` |
| Formal Conjectures | `9097e2f90e66d2f6244209cb1c07f7120d17ec53` |
| Mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` |
| Lean | 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` |

`request.json` pins every materialized upstream tool, the catalog and three extra registries, the small placeholder registry, the four original canonical sources, and the official runtime binaries. The four canonical sources retain their full original imports. The author proof is copied byte for byte into the fresh upstream checkout at its exact registered path.

## Genuine stock execution

The workflow creates separate driver, current-upstream, original-author, and genuine Formal Conjectures checkouts. It restores the pinned Mathlib cache and provisions 16 GiB of swap on its disposable hosted runner. The Formal Conjectures project must contain no previously built OMA canonical modules or Owner36 research helpers before the stock run. This isolation matters because the author's proof uses names overlapping the separate modular research development.

The driver executes exactly one stock check, with working directory set to the upstream checkout:

```text
bash tools/check.sh proofs/oeis-a325480.R1.H3.R2.H3.R1.H2.lean ABSOLUTE_VERDICT_PATH
```

`OMA_FC` points to the genuine fresh runtime checkout. The checker retains its own staging/build/submission deadlines of 60 / 1200 / 1800 seconds, its actual lint rules, default proof compiler options, trusted exact-statement guard, random nonce, source-positioned axiom audit, and accepted-verdict logic. An outer `/usr/bin/time -v` recorder and `timeout --kill-after=30s 3600s` bound the whole invocation without relaxing those internal limits. The runner's `OMA_NO_LOCAL_CHECKS` restriction is respected if present.

There is no custom dependency-object injection or second proof compilation for additional evidence. The stock checker itself stages and builds the exact four canonical ancestors, then checks the author's full proof.

## Acceptance and retained evidence

`stock_accepted:true` requires the actual command to exit 0, the unmodified checker to emit `verdict:accepted` with its exact kernel/axiom reason, and the recorded theorem/import/target to match:

```lean
theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H2
```

The stock verdict must include its statement guard confirmation and the final theorem's standard-only axiom report. The same proof, tools, registries, and canonical source bytes must match before and after execution. The canonical sources actually staged by the stock checker and their genuine native objects, including private/server companions, are retained.

The artifact contains the original author source, exact trusted inputs, committed harness/workflow bytes in ordinary provenance paths, runtime/package fingerprints, original and stock-configured Lake files, before/after input identities, entire outer checker stdout/stderr, GNU time resource report, exact checker verdict, canonical native objects, and a complete checksum inventory. Failures remain failures and preserve their observed output.

The stock checker intentionally keeps only the final 6,000 characters of its internal Lean log in the verdict and removes its temporary submission/inner-stderr files. This wrapper preserves exactly what the unchanged checker exposes; it does not describe that retained tail as a complete inner Lean JSON stream.

Deploy the three harness files under `verification/a325480/session-l8f5/pr227235-stock/`. The dedicated workflow is `.github/workflows/a325480-pr227235-stock-l8f5.yml`, with job name `pr227235-stock` and artifact name `a325480-pr227235-stock-l8f5-<run>-<attempt>`. Only the driver, request, and workflow trigger a new run. An independently authenticated successful artifact is still distinct from upstream processing or a merge of the existing PR.
