# E138 current stock checker replay

This packet checks the four original files associated with upstream PR #222000.
It records local stock-checker acceptance separately from the PR's metadata,
queue state, or eventual upstream merge.

## Immutable inputs

- Current upstream snapshot: `50e65bde601b00d271f09bd522eeb4759e00688f`.
- Original submission commit: `7def0ab427ac865bd3b0d20ca2334b6d915de985`.
- Source-identical refreshed head: `e1d07d7c8ffe9bb4af9bde4b8741b6494f08f34e`.
- Original and refreshed source tree: `a831b6e738c9a6c919e89599280ce75cb7fde356`.
- FormalConjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Lean: `leanprover/lean4:v4.33.1`, compiler commit
  `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

`config.json` binds each original file to its Git blob, SHA-256, byte count,
required import, exact theorem and target, and immediate prerequisite. It also
pins the stock checker, guard, linter, stager, prerequisite checkout script,
and catalogue. The driver snapshots every file under the pinned `tools/` and
`data/` directories and checks that snapshot around every stock invocation.

## Native invocation used

The shell starts from `/workspace/scratch/be1be249ffd4` and uses the existing
official Lean installation. The driver sets its own private `OMA_FC` and
`OMA_CHECK_GIT_SOURCE=1`. It rejects inherited `LEAN_PATH`, `LEAN_SYSROOT`,
`OMA_FC_TEMPLATE`, or `OMA_FC_SHARED_SOURCES` overrides and respects
`OMA_NO_LOCAL_CHECKS`.

```bash
source /workspace/scratch/be1be249ffd4/runtime/lean-env.sh
python3 /workspace/scratch/be1be249ffd4/coord-erdos138/verification/erdos138/session-c022/driver.py prepare \
  --workspace /workspace/scratch/be1be249ffd4/erdos138-current \
  --results /workspace/scratch/be1be249ffd4/coord-erdos138/verification/erdos138/session-c022/native-current \
  --formal-template /workspace/scratch/be1be249ffd4/oma/.oma/formal-conjectures
python3 /workspace/scratch/be1be249ffd4/coord-erdos138/verification/erdos138/session-c022/driver.py check \
  --workspace /workspace/scratch/be1be249ffd4/erdos138-current \
  --results /workspace/scratch/be1be249ffd4/coord-erdos138/verification/erdos138/session-c022/native-current
```

To reproduce elsewhere, use a fresh workspace and result directory. The
`--formal-template` option reuses the package cache of an exact, clean pinned
FormalConjectures clone. The new FormalConjectures sources, Git checkout,
generated build tree, and staged reduction libraries are private; package
cache files are shared through a symlink. All nine package revisions and their
tracked source integrity are recorded before and after checking. Omitting this
option creates a fresh FormalConjectures clone and runs its ordinary cache
download. The `lean` and `lake` commands must resolve to the pinned toolchain.

## Dependency order and acceptance gates

The reduction is checked first in a local one-file commit whose first parent is
the pinned upstream snapshot. Only after its stock acceptance does the driver
check H1, H3, and H4, each in its own one-file commit whose first parent contains
that exact accepted reduction. The stock `tools/proof_checkout.py` reads
prerequisites from `HEAD^1`; the driver verifies that parent blob and the actual
staged import bytes. The ordinary `tools/check.sh` is then invoked unchanged.

Acceptance requires all four original verdict JSON files, each with exit code
zero, `verdict: accepted`, the exact file/type/theorem/target/import, `ok: true`,
no lint errors, the stock standard-axiom acceptance reason, and the stock guard
confirmation. The reduction must retain four hypotheses. The driver relies on
the unchanged stock checker's nonce and line-bound authentication of guard and
axiom output; it does not replace that audit with a separate regex.

`native-current/receipt.json` records the outcome and every subprocess command,
exit status, duration, and raw stdout/stderr digest. Original source bytes,
unaltered stock verdicts, trusted-input hashes, local parent commits, and staged
library source bytes remain in the same packet. A failed or interrupted run is
kept as failed or incomplete and is never rewritten as accepted. No remote ref
is changed by this driver, and no hosted workflow is used.


## Completed result · sess-20261210-0111-c022

**Accepted locally by the unchanged current stock checker: 4 of 4.** The
[full native receipt](native-current/receipt.json) binds the original source
blobs and current upstream snapshot. Its SHA-256 is
`555d75882c92f5f280994d8ef18b72c7e84cd798e493ff76f4225295b7d37dac`.
All 111 recorded commands exited zero. Every captured command stream was
rehashed and matched; all four stock stdout streams are empty. The official
verdict logs each retain one nonfatal duplicate-module-docstring warning in
the generated submission, an authenticated guard success, and only the
three standard axioms. These diagnostics are not suppressed.

| Original source | Current verdict | Total checker time |
|---|---|---:|
| Reduction, four hypotheses | [accepted](native-current/verdict-1.json) | 343.70 s |
| H1, three-term case | [accepted](native-current/verdict-2.json) | 236.75 s |
| H3, iteration schedule | [accepted](native-current/verdict-3.json) | 152.53 s |
| H4, four- and five-term increments | [accepted](native-current/verdict-4.json) | 241.55 s |

See [compact summary](accepted-summary.json), [all 236 recorded file
hashes](native-files.sha256), and [head reconciliation](head-refresh-independent-review.json).
The reduction retains the higher-order H2 hypothesis. This packet does not
claim the full conjecture, an upstream batch verdict, or an upstream merge.
The unchanged input tree was synchronized to the existing PR by one empty
descendant; live-main merge-base comparison contains exactly these four
files. The raw PR view's stale-base discrepancy is recorded separately.
