# Original row 631: independent native-CI result reconciliation

Session: `sess-20261214-0600-3beb`. Reviewer: `/root/audit_prs`.

**Verdict: the exact original ordinary-9749 row passed its complete native proof gate, and its exported text evidence has been independently reconciled.** This is a finite component result, not completion of H3 or Erdős 1052.

## Run and source identity

- [Workflow run 49233652865, attempt 1](https://github.com/tharunekam/math-work/actions/runs/49233652865): completed successfully.
- [Assigned row631 job 151463235138](https://github.com/tharunekam/math-work/actions/runs/49233652865/job/151463235138): every setup, native verification, upload, and cleanup step succeeded.
- Workflow/control head: `b18a369b511ca4966e553b6ccbef0c2e1ffe8569`.
- Exact proof source commit: `cb49e161e705c0b09f3469d4926cce9bd39c7740`.
- Reviewed and executed verifier SHA-256: `121c9281536142c976b8a83e88fb2d5f170d77fbccbf276a4c07e0f5279bed15`; Git blob `018cf694a266791a38bf4b84019feef5eeed68ba`.
- Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, with the byte-pinned official archive and both pinned executables.

The original contract is `CellOrdinary9749.lean`, SHA-256 `078fcfed74e438d8a890976c3b20c09add879e476d8fca0693c5812bc6ae30c0`, Git blob `4edb8f72fa2a99110a389f5aaa1f4271caf6452b`. All 29 bound inputs were independently retrieved from the exact source commit and matched the recorded SHA-256, Git blob identifier, and byte count. Those files total 451829 bytes. The pinned construction audit and its 23 row-module hashes also agree.

## Reconstruction and per-command checks

The decoded GitHub job log is preserved as `job.log`: 452507 UTF-8 bytes, SHA-256 `852e06ddd52d2f6837e578ff94ec0e269aeb2dddf4e843e86605efe9d5e6a310`.

I parsed all 240 `E1052_TEXT` chunks, rejected invalid metadata/paths or duplicate indices, enforced the producer's exact 6144-byte chunking, decoded canonical base64, checked UTF-8, reassembled each file in index order, and recomputed every full-file SHA-256. This produced 226 exact files totaling 192087 bytes. Their contents are preserved unchanged under `text-evidence/`; `reconstructed-files.json` records every length and digest.

The independent SHA-256 implementation was checked against standard empty-string, abc, and quick-brown-fox vectors and against the previously reviewed verifier's exact known digest. UTF-8/base64 round trips included non-ASCII text. The executable codec source used for reconstruction is preserved separately.

All 55 `E1052_STAGE` records agree with their reconstructed receipt files, reservation commands, and the final result. All stdout/stderr bytes and digests reconcile. Every actual command, target module, working directory, import path, and dependency order matches the reviewed plan. There are no missing or extra phases.

The reconstructed final-result SHA-256 is
`3a7801423d6022867879a1c59140df7a4dbfd76116ca470fc143507237a630d4`.
Its JSON also matches the standalone `E1052_RESULT` event.

## Complete native coverage

The gate performed 27 strict compilations and 27 kernel replays:

1. The unchanged PureNumericDefault foundation was compiled and replayed with `--fresh`, closing the imported Init environment.
2. Composition, Adapter, Data, Initial, all 20 numbered segments, and Assembly were compiled and replayed in dependency order.
3. The exact explicit contract guard was compiled and replayed as the 27th module.

Together with the version command, these are the complete 55 phases. The import graph has exactly 26 project modules plus the guard, all imported dependencies precede their users, and only the fresh foundation has external Init imports. The sealed-object manifest contains exactly the corresponding 27 object bindings and no sidecar entries.

Every command returned exit code 0 with `stopped_by: null` and no monitor error. All stderr streams are empty. All 26 proof-module compilation stdout streams are empty; the guard's expected expanded-type and axiom output is preserved. Every kernel stdout identifies exactly its intended replay target.

The longest phase was the fresh foundation replay at **58.489 seconds**. Total recorded phase time was **154.426 seconds**, and peak sampled process-tree RSS was **1699188 KiB**. All phases stayed within the fixed 300-second and 3500-MiB limits.

## Original types and axioms

The guard successfully checked the original `position`, `accepted`, and `closed` propositions. The expanded output uses the canonical row/certificate tables, original index 244, base 9749, the original certificate, exponent 53, and canonical search semantics. Its normalized axiom reports are:

| Theorem | Axioms |
|---|---|
| `E1052H3Ced9.Remaining.Ordinary9749.position` | `propext` |
| `E1052H3Ced9.Remaining.Ordinary9749.accepted` | `propext`, `Classical.choice`, `Quot.sound` |
| `E1052H3Ced9.Remaining.Ordinary9749.closed` | `propext`, `Classical.choice`, `Quot.sound` |

The exact theorem names, ordering, terminal universe-suffix normalization, and whitelist were independently checked against the preserved guard stdout. No altered target or additional hypothesis was accepted.

## Artifact boundary

GitHub advertises artifact **16725507926**, `e1052-row-631-3beb-49233652865-1`, at **4189348 bytes**, with digest
`sha256:17765ce7f9eed50d5d251d66528772ee0667b3f6968f6a653885df0b811935e1`.
That identity and advertised digest agree with the upload log, run, attempt, and workflow head.

**The artifact ZIP was not downloaded or extracted for this reconciliation, and its advertised digest was not independently recomputed.** The binary object bytes and full SDK inventory contents were not independently downloaded. Their sealed hashes and successful native replays are reported by the pinned, reviewed CI verifier; this review independently checks the complete exported text evidence and immutable Git source inputs.

The archive therefore supports the stated native proof-gate result and exact text reconstruction. It must not be described as authentication of the artifact ZIP or a second local execution of the binary proof objects. The earlier interrupted local fresh replay is preserved as historical incomplete evidence and is not relabeled as a success.
