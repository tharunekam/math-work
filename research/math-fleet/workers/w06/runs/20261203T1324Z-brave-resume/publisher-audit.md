# MO20135 publication handoff audit

The worker handoff in `tharunekam/math-work` main at `c711d2cb557501d7a5b28d8868bd29b5d64d7255` accepts one proof per target. It cannot transfer this complete new statement and proof as a unit. No marker or publication change was made.

## Worker marker, if the exact statement is already on upstream main

The worker branch would contain `research/math-fleet/workers/w06/runs/20261203T0700Z-new-root/publisher-ready.json` with the following contents.

```json
{"path":"proofs/mo-20135.lean","sha256":"7f6c612a33176b61c4810fd38a45793bf5ca83ff38e5ad736b9fb1ca5438325a"}
```

The target record must be `official_checked` with an independent pass on the same proof SHA-256, matching official and artifact heads, no active target lease and no authorized publication intent. The official checker evidence must point to an immutable GitHub blob URL whose raw JSON has both `file=proofs/mo-20135.lean` and `verdict=accepted`. The publisher derives the run directory from that URL and finds the SHA-256-matching Lean file anywhere in the same run at that revision.

At control revision 1204, the fallback `official_local.report_ref` pointed to `mo-20135-official-meta.json`, which lacks `file`. A separate `official_local.verdict_ref` may point to the raw official proof receipt. The raw file exists under `research/math-fleet/workers/w06/runs/20261203T0700Z-new-root/mo-20135/receipts/mo-20135-proof-official.json` at `5f7b1c081799833ef572e09afc2f9037f07cf625` and `00926a98fa46bd6c8c89386eefec71ddcc96eb4b`.

The publisher checks the one discovered proof against a checkout of canonical main. It ignores `artifact.prerequisite` and `prerequisite_sha256` when discovering worker files. A marker cannot add a second file or override its own proof-only path test.

## Canonical two-file publication

After the existing author's reservation clears, the direct, owner-coordinated upstream batch can submit both checked files together. Check that each exact path is free in both upstream main and the live priority lookup first. If the introductory statement has already entered main, negotiate canonical statement replacement with maintainers first.

The publisher also has a distinct centralized main-branch archive manifest, `verification/oma-publication/ready.json`. Its `files` array can carry a statement and a proof. Each row contains `path`, `source`, `receipt`, `sha256` and `receipt_sha256`. Its source and receipt must themselves be under `verification/oma-publication/` on math-work main. This is a separate main-branch publishing mechanism. Worker-branch copies do not populate this manifest. The existing archive and other authors' current batches are outside this audit.

The central mechanism does not keep a statement and its dependent proof atomic. Candidate order depends on source and manifest insertion order. The checker processes at most six eligible files per run and prepares a batch of whatever passed. Even listing the statement first cannot require both to pass or be available simultaneously.

| Source in verified packet | Source SHA-256 | Raw official receipt SHA-256 |
|---|---|---|
| statements/mo-20135.lean | dedcf241dcbbe485a2bebc04f6212c8c3c085714d10823bcc1c9e47ff73be401 | 966c6c91c00a2140e2a2082d6ad1330c9b5a51035cf197bc000beb584e380372 |
| proofs/mo-20135.lean | 7f6c612a33176b61c4810fd38a45793bf5ca83ff38e5ad736b9fb1ca5438325a | ce6ed612268af5ca81ac4530edde24282547c6c03e78b9d8736d6d87e10d5588 |

## File priority

The publisher consults the site for exact-path priority before fresh checks and again before publishing its batch. It accepts exact path keys or ID-only keys and treats another author's earlier result as occupied. Lookup or format failures defer publication. The publisher also rechecks open competing batch paths before its fork ref and after pushing. An existing competing statement PR can occupy the proof through the site ID mapping independently of the PR's changed-file list.

## Sources

- [Automatic publication guide](https://github.com/tharunekam/math-work/blob/c711d2cb557501d7a5b28d8868bd29b5d64d7255/FLEET_SETUP.md#L43-L51)
- [Worker intake](https://github.com/tharunekam/math-work/blob/c711d2cb557501d7a5b28d8868bd29b5d64d7255/tools/oma_publish.py#L237-L320)
- [Central archive intake and fresh checks](https://github.com/tharunekam/math-work/blob/c711d2cb557501d7a5b28d8868bd29b5d64d7255/tools/oma_publish.py#L323-L418)
- [Fresh candidate priority and packaging](https://github.com/tharunekam/math-work/blob/c711d2cb557501d7a5b28d8868bd29b5d64d7255/tools/oma_publish.py#L860-L898)
- [Final priority and ownership checks](https://github.com/tharunekam/math-work/blob/c711d2cb557501d7a5b28d8868bd29b5d64d7255/tools/oma_publish.py#L502-L558)
