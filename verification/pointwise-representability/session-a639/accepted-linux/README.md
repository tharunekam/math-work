# Accepted Sun finite-helper verification

Session: `sess-20261210-0037-a639`.

The four exact research modules in source commit `2882236bd19b53a7b6a36465e176a75ef3558218` passed strict compilation, a named audit of all **47 public theorems**, and four separate full fresh-kernel replays.

This packet concerns finite combinatorial helpers and the exact finite certificate. It does **not** assert the registered Sun conjecture, an upstream checker verdict, or completion of the remaining arithmetic/CRT assembly.

## Executed verification

- Run: https://github.com/tharunekam/math-work/actions/runs/48448446477
- Job: `148818152185`
- Exact runner Git blob: `5f7f78b1a376445d10c4678bf241b831f91e4910`
- Lean: `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)`
- Official release archive SHA256: `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`

| Module | Public theorems | Strict compile | Fresh replay | Exact source Git blob |
|---|---:|---:|---:|---|
| SunDigitPeelingA639 | 9 | 0.287 s | 5.541 s | `925148f7370baccb6462eda6c03a0ba145653bdd` |
| SunDigitPeelingCompositionA639 | 9 | 0.305 s | 5.586 s | `2a8d5644bc89394222f6fc45bf3abfc38eca7f77` |
| SunCoreCapacityA639 | 14 | 0.384 s | 5.664 s | `6051b4aaed6da6dff3dc43c63834c9f6b0984c54` |
| SunPeelingCertificateA639 | 15 | 24.007 s | 18.838 s | `31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f` |

All 17 recorded commands returned exit code zero. Every strict compilation produced empty stdout and stderr. The public theorem audit contains exactly 47 type reports and 47 actual axiom reports. Every reported axiom belongs to the approved set `propext`, `Classical.choice`, `Quot.sound`.

The compiler arguments include `-DwarningAsError=true -DElab.async=false -DmaxHeartbeats=4000000 -DmaxRecDepth=4096 --json`. Original source-scoped performance settings are retained. The separate replay command is `leanchecker --fresh --verbose <module>` for each of the four modules. This replays imported and defined declarations in an empty environment using the official Lean kernel; it is not an external independent kernel implementation.

## Raw evidence and byte authentication

`artifact.zip` is the original complete GitHub Actions artifact, including all 60 members and compiled object/IR files. Its exact size is **5,433,113 bytes** and its SHA256 is:

```text
1c42189ed08b83f4f4e6711a407729423666209973857950c9769702f6997a15
```

Artifact ID: `16357005909`. The archive's Git blob is `f637f9894a382ce0941752ab304f8757f89d5602`.

The unmodified `receipt.json`, original command stdout/stderr, generated axiom-audit source, and original four Lean sources are also preserved as directly readable files at their original relative paths. Binary compiler outputs remain intact inside `artifact.zip`. `artifact-member-hashes.json` records the size, SHA256 and Git blob hash of every original archive member.

The raw receipt SHA256 is `1da1a20267645f0c7ec60fcebb83080648288dc043dc47c94a7145151173e2c9`. The complete raw GitHub job log is `job.log`; Actions artifact metadata is `artifact-metadata.json`.

## Independent receipt checks

`independent-audit-summary.json` records an executed byte-level audit of the downloaded archive. It checked the official artifact digest, source and harness Git blobs, all raw command hashes, all recorded compiled-object hashes, empty strict compiler logs, exact generated audit bytes, 47 approved theorem axiom reports, and all four fresh-replay markers.

`independent-command-audit.json` additionally checks the exact ordered list of 17 commands, compiler/replay argument vectors and working directories, and independently reparses all 47 raw axiom lists. `independent-review.json` records a second agent's independent comparison of all 94 informational messages, theorem names and line positions, and all 17 full command records.

`audit_artifact.py` preserves the original byte-audit program. Supply a freshly authorized artifact download URL through `ARTIFACT_DOWNLOAD_URL`; it authenticates the fixed archive before inspecting it. Its optional stdin protocol served bounded chunks for archival. The URL itself and credentials are not stored in this packet.

Earlier local-only controller receipts accurately documented executor loss. This completed hosted packet now supplies the full durable raw evidence for all four modules.
