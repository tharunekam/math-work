# W9061565 density and endpoint verification — completed

This directory records the completed metadata-only repair and verification scope for session `sess-20261210-0036-cca8`. The two existing repaired runs both succeeded on source commit `cf6c2e139ec25434b64340e6d36ab84917ab18fb`. No new run was requested for this archive.

| Suite | Run | Job | Compiled source modules | Exact public axiom reports |
| --- | --- | --- | ---: | ---: |
| endpoint | [48442647893](https://github.com/tharunekam/math-work/actions/runs/48442647893) | [148798082315](https://github.com/tharunekam/math-work/actions/runs/48442647893/job/148798082315) | 18 | 13/13 |
| difference-density | [48442649310](https://github.com/tharunekam/math-work/actions/runs/48442649310) | [148798088118](https://github.com/tharunekam/math-work/actions/runs/48442649310/job/148798088118) | 16 | 51/51 |

All module, setup, audit and overall check exits are zero. The compiler emitted no errors or warnings. Every audited declaration uses a subset of `propext`, `Classical.choice` and `Quot.sound`. The complete raw job logs also retain GitHub's platform notices, including its action-runtime deprecation notice.

## Immutable inputs

- Lean: `4.33.1`, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Original worker source: `e64e65934ad7dcf82311d83e3a4cb243a127bef6`.
- Verified repair source: `cf6c2e139ec25434b64340e6d36ab84917ab18fb`.
- Prior pending checkpoint: `c90fc0a219f55d9a6e66b6f8b7763eb08ed990f3`; its exact JSON bytes are retained in `pending-checkpoint.json`.
- Receipt-archive scope reacquired in the shared ledger at `7a2318e60e3d162224a0177ce77b83870f91b749`.

The original source authorship, proof pins, prior successful sibling receipts and independent repair review are retained in the checkpoint. The earlier repair changed two module docstrings and the two checkers; its recorded comparison verifies that removing the added docstrings restores the original proof bytes. This archive changes only files below this verification directory.

## Evidence layout

Each `completed/<run>/` directory contains the full decoded verification receipt, original artifact metadata, current run and job status, complete raw GitHub job log, exact raw axiom transcript, exact audit source, checked axiom census, source SHA-256/Git-blob/byte inventory, every recorded exit, artifact member list and dependency/compiler revisions. The parsed source inventory corresponds to the archived source manifests; original proof sources remain at the immutable repair commit and in the identified ZIP artifact. The `artifact/` subdirectory preserves every original non-source ZIP member byte-for-byte, including individual compiler logs, `cache.log`, `check.log`, raw exit files and source manifests. `artifact-inventory.json` records SHA-256, Git blob, byte count and ZIP CRC for every member, including each original proof source. The receipt also preserves the SHA-256 of the artifact's original `check.log`.

The ZIP artifacts were independently downloaded and checked in memory: their SHA-256 digests match GitHub's artifact metadata, ZIP CRCs are clean, paths are safe, every archived source matches both its SHA-256 and Git blob manifest, and every expected public axiom report is present. The evidence here retains the resulting complete decoded receipts and full raw job logs; the ZIP downloads remain identified by stable artifact API URLs and digests, without temporary signed download URLs.

| Suite | Artifact ID | ZIP bytes | SHA-256 |
| --- | --- | ---: | --- |
| endpoint | 16353624538 | 53290 | `1e2e8d737d6f7097655e6002349c7008453bce2902d913bd238bed8debaadb4c` |
| difference-density | 16354222784 | 49590 | `aafe45af5fab34eb22e27ae80528b76754c070a7e514330c237f0fcc99826e65` |

## Completion and publication

`completion.json` records the successful results and independent verification checks. `checkpoint.json` advances the prior pending state to completed. `archive-files.json` records Git blob identifiers for the preserved files.

The first native clone/pull attempt could not launch because the exec server was offline (HTTP 502). After the runtime recovered, a fresh ephemeral sparse clone and `git pull --rebase` both succeeded at the pending checkpoint head. Publication uses that fresh branch head, a GitData commit based on its exact tree and a non-forced expected-head CAS. The full transport record is retained in `archive-transport.json`. No shared branch is changed and no job is rerun. Completion concerns only this verification and receipt-archive scope; the registered parent H2 theorem remains open.
