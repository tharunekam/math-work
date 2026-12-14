# Independent reconciliation of original row696 CI

Session: `sess-20261214-0603-a4gm`

## Result

GitHub Actions run [49234332540](https://github.com/tharunekam/math-work/actions/runs/49234332540), job `151465468235`, completed successfully. The actual CI receipt supports the unchanged original packet row696: ordinary table position 594, base 18593, original certificate, original numeric Boolean acceptance and `(WitegForest.searchMode 18593 53 WitegForest.Mode.ordinary).unresolved = 0`.

This review independently retrieved the terminal run/job metadata, exact control sources and decoded job log. It reconstructed all 200 exported files from 206 ordered chunks, checked their exact byte lengths and SHA-256 digests, and matched them against the 397-entry artifact export index. The receipt contains 46 successful strict compiles, 46 successful target-only native checker replays and one exact Lean version check. All 33 segment modules are present; 42 named standard-axiom reports match the exact 3 scanner, 6 row/contract and 33 edge theorem names. Every required command exited 0 without timeout, memory-limit, interruption or cancellation flags.

The local executor remained offline. Native compiler and checker execution occurred in GitHub Actions. This independent step executed JavaScript evidence reconciliation; it did not execute Lean locally.

## Immutable bindings

| Item | Value |
| --- | --- |
| Control/event commit | `7abd5f501931eede65cc762793fdd7e5a9e49f9b` |
| Candidate commit | `09ccdd3ccdd4555a4adcddbf3d36eba887226d6a` |
| Original source commit | `61fa3e91347285df3e135ed9ecc204f34b9a0f56` |
| Reviewed CI driver SHA-256 | `190de281203235d39692756988442d96afa5d93536c4215aead93f5d2f1961c0` |
| Source manifest SHA-256 | `51ecbdc53e9a6eeba0a52c3569ce25ca281e50f188ee268c7699211e86212e3c` |
| Actual receipt SHA-256 | `fc5b3261abbd7d2690a78bf6a18b6d15ffdf84844276629698128e6217bdd08f` |
| Decoded log, reencoded UTF-8 | 489,373 bytes; SHA-256 `790a6f58af1ac9d33f1ec0b1fc2cbeb46551919cff2575a88c7f70cb657fb1da` |
| Original certificate source SHA-256 | `40b63a7470fd85bb7ff0d77aff11ff8e28c92a5ad5ff60d747f31dd81e5253cf` |
| Original verifier source SHA-256 | `a79cd8ce002cbd6c952e536a0fa31ebb0be92ad586ae40a4ac2811f1bc4e3e1c` |
| Literal ExpectedTypes source SHA-256 | `6ce80b6fb2675f3864195ccd569afeee328cc23a35f49f3a5417b2df2b6f1200` |
| Independent JSON SHA-256 | `e32565b60eca343ce8e140b018d3104a46ebdaddfe8acb02d3b4ab3952594245` |
| Independent reconciliation JavaScript SHA-256 | `7c85d9e14e1c3eba49c50dfd4eafff2647ac73ecd3a90b825c1deec0c095ca06` |

## What was checked

The immutable manifest fixes 46 modules: eight common imports, Binding and Checkpoints, Seg000 through Seg032, Accepted, ExpectedTypes and SegmentAxioms. Their staged source hashes match the receipt and artifact index. Every non-core import belongs to an earlier manifest module. Every actual compiler invocation uses the authenticated absolute Lean binary with `-j1 -DElab.async=false -DwarningAsError=true -M1800`; every native replay uses the absolute checker with `--verbose Module`. Actual successful replay stdout is exactly `replaying Module\n` and stderr is empty.

The 46 compiled object hashes agree between receipt and artifact index. Complete command stdout and stderr bytes were exported and independently hashed. RSS-file and unexported source/object hashes were compared as metadata against the export index; those unexported files were not independently downloaded here. The Lean release archive digest is `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`. Actual version output is Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, x86_64 Linux Release.

The checker replays are target-only and do not use `--fresh`. All 46 non-core modules were rebuilt and replayed in this same CI run. This is a scoped row proof, not the official stock checker, registered H3 or root theorem.

All 33 full-field segments are retained. The original word contains 805 encoded instructions and leaves seven pending states after becoming zero. The final seven 1-fuel steps consume valid action 0 cases, so the composition uses 812 actions and reaches the exact empty-pending, zero-word cursor. The literal ExpectedTypes module checks the original full hexadecimal certificate and original table position directly; a theorem only about a replacement packed test would not satisfy these contracts.

## Earlier failed run and narrow harness correction

Run [49233087245](https://github.com/tharunekam/math-work/actions/runs/49233087245) remains failed. Its receipt SHA-256 is `71e0acf6ea9bade20d952106473d142b366fbc30e64bf6c2839e3edd26550783`. Independent reconstruction verified 31 exported files from 32 ordered chunks against 101 index entries.

That run compiled unchanged PackedWorklist successfully, but the harness incorrectly expected empty stdout. The actual 288-byte stdout, SHA-256 `af0bfc43dd850f6f8838b5a0b51e06979da682061f9b3321be1f9264454a23d1`, contains exactly the inherited `scan_sound`, `sound` and `single` axiom reports, each limited to `propext`, `Classical.choice` and `Quot.sound`. PackedWorklist replay and row segment checks had not run.

The independently reviewed correction at `eb5c4209d99bccb6721f470ebafa2d0209355b57` changed only verify.py and README. Its seven driver changes add the three fixed ordered scanner names to the existing strict parser and require 42 total named reports. Compiler/checker gates, all source pins, all 46 modules, all 93 proof-tool gates and all resource bounds remain unchanged. The correction neither edits proof sources nor reclassifies the old failure. The complete new run above supplies the successful result.

## Execution facts and limits

The verification driver ran from 2026-12-14T07:20:27.474339Z to 07:21:59.079378Z, wall 91.605151069 seconds. The maximum recorded per-command sampled RSS was 883,680 KiB for the Seg023 compiler; its replay peak was 862,968 KiB. These are CI process-group sample figures, not an independently sampled machine-wide peak.

Artifact `16726816830` is named `e1052-row696-a4gm-49234332540-1`. GitHub reports 4,402,940 bytes and digest `sha256:0ad65ec3072d7383d9d506cefe1b0bedf78835c6f18156cffd555be378e3a6ee`. The artifact ZIP was not downloaded or independently byte-hashed while the executor was offline. Its API digest is recorded as API metadata only.

The exact row is proved and checked. No claim is made that the registered H3 assembly, all original rows, upstream stock checker, upstream merge or overall Erdős 1052 statement has completed.
