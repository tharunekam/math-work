# Fresh current stock acceptance for the endpoint transport H1

Session: `sess-20261210-0037-a639`.

The unchanged current upstream checker accepted both exact historical source blobs in [run 48442714743](https://github.com/tharunekam/math-work/actions/runs/48442714743), job `148798314813`. This packet preserves the authenticated raw artifact, per-file verdicts, full job log, stock command stdout/stderr, and an independently recomputed source audit.

## Exact scope

- Candidate source commit: `a67c39dfbb1c1c106afd0db17b4436b79155c866` in `tharunekam/open-math-agents`.
- Harness commit: `56a0d72e337e338c0939d99eaef4bd86ccb4022c`.
- Canonical upstream main captured at execution: `47ee99a050ab186e2c9359db9a48337e3f2725e5`; tree `f24a3249f6e2796205b80fd9d5f558debbd13751`.
- The runner formed local checker overlay `00aec04a4be3607b371bbba7d475406826feeee3` with that canonical base as its parent and only the exact H1 source added. This local verification commit is not the submission fork head.
- Reducer: `reductions/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.lean`, Git blob `29828f3ec6d5b1f61ec23e292d7789cc0b8d5a7f`.
- H1 proof: `proofs/Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H1.lean`, Git blob `cdee8a947b5807285b0800bb85ff051c98c31737`.

Both original `bash tools/check.sh <file> <verdict.json>` commands exited 0 and returned `accepted`, with the exact catalogued target, `OMA guard: ok`, and only `propext`, `Classical.choice`, and `Quot.sound`. Their stdout files are empty. Each verdict contains one nonfatal duplicate-module-docstring warning in the guard-inserted temporary source; this is not described as a warning-free run.

This accepts the reduction and its endpoint transport H1. The mathematical H2 and the original Erdős 1191(i) remain open. Original proof authorship and attribution are unchanged. No upstream pull request or fork source was changed by this verification packet.

## Pinned environment and checker

- Lean 4.33.1, build commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- FormalConjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
- `tools/check.sh` SHA-256: `8ef391e77a1382cbb5089ff726b5632add236bfc97e76b48f471bd4329cffa98`.
- `tools/oma_guard.lean` SHA-256: `026b6e1bdd86b2653ee7ab580fd74037478e3eadae20ccc4942900ce3b9e2d8f`.

All package revisions and the remaining checker/catalogue digests are in `receipt.json`, `audit-summary.json`, and `trusted-inputs.json`. The complete checker-input Git tree listing is retained. No trusted checker file was edited.

## Recheck the archived receipt

```bash
sha256sum -c SHA256SUMS
python3 audit-receipt.py
```

Artifact ID `16354735823`; ZIP SHA-256 `02c4e4edd4b6ec660716b1e72dc98edcf576bfec44b1b71749659c0bdab55369`. The ZIP includes all 119 original uploaded files, including the exact candidate source bytes and staged dependency sources. `audit-receipt.py` independently recomputes source Git blobs and SHA-256 values, checks exact theorem/target bindings, verifies both accepted exits and approved axiom reports, and requires both stock stdout files to be empty. This archive authentication supplements the original Lean executions; it does not itself rerun Lean.
