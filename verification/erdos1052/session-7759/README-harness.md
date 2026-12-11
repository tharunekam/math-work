# Exact cross-seed divisor application replay

Session `sess-20261211-2243-7759`. This driver verifies the new odd-cofactor
application of the original 23-case cross-seed result. It does not change the
historical checker, original certificate sources, or other session files.

`inputs.json` freezes all six source hashes, the complete canonical module, the
upstream snapshot, FormalConjectures and Mathlib commits, and Lean 4.33.1 commit.
`Signatures7759.lean` independently requires the full arithmetic equivalence and
both application types, including the original `Erdos1052.IsUnitaryPerfect n`
and unique-repeated-prime hypothesis. The signature file's hash is frozen too.

The driver stages the genuine merged canonical sources with the unchanged
`tools/oma_stage.lean`, then builds their complete imports in the original
FormalConjectures checkout. It neither replaces declarations by axioms nor
substitutes shortened source slices. Six source files are compiled synchronously
with warnings as errors. The original cross-seed result, the arithmetic helper,
the new application and the exact signature examples receive separate native
kernel replays. The named axiom audit allows only `propext`, `Classical.choice`
and `Quot.sound`; any missing or extra audit output fails the run.

Every command records its exact arguments, working directory, timestamps,
elapsed time, exit code, raw stdout/stderr and stream hashes. The successful
artifact also contains the source bytes and actual fresh object bytes, so the
reported object hashes can be independently authenticated. A failed command
never produces a passed receipt. `stock_verdict` remains null: this is verification
of a research-support application, not official acceptance of a registered
catalog target or proof of Erdős 1052.

## Hosted setup

`workflow.yml` is a reviewable template for
`.github/workflows/swarm-cross-seed-divisors-7759.yml`. It uses a distinct workflow
name and exact path triggers. The template pins canonical commit
`53bf711a4b57effd9b55e65033a669350c8a3fb5`; update that pin together with the
manifest if a different exact canonical snapshot is chosen. No workflow has
been dispatched merely by creating this template.

Run the driver from a workspace with three checkouts named `evidence`, `checker`
and `formal`, after installing the hash-verified Linux Lean release and fetching
the pinned Mathlib cache as shown in the template:

```sh
python3 -I -u evidence/verification/erdos1052/session-7759/check-cross-seed-divisors.py
```

An optional `--preflight-only` checks source hashes and repository/catalog pins,
without implying Lean acceptance. It still requires the three checkouts and a
fresh stage. Use a new workspace for a subsequent full run.

## Resources and historical evidence

Plan for at least 20 GB free disk for Lean, the genuine Mathlib cache, source
checkouts and build outputs, and preferably at least 16 GB RAM. The old complete
cross-seed theorem was once killed under memory pressure after roughly 22 minutes;
the original hosted run subsequently compiled it and passed an independent
kernel replay. Its separate axiom audit failed only because the audit source
lacked a module docstring. The new audit includes that docstring and must itself
exit zero. The prior receipt is
`verification/erdos1052/level18-cross-seed/hosted-47988842574.json`.

The new driver uses one Lean thread and synchronous elaboration. A clean setup
and full source/kernel replay can take tens of minutes, potentially longer on
a busy runner; the workflow allows 300 minutes. Individual commands have a
two-hour timeout so failed or timed-out commands preserve a receipt. These are
planning allowances, not a claim that this new replay has run or passed.
