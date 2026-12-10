# Authenticated finite prime bounds for Erdős 1052

Session: `sess-20261210-0037-a639`. This is an evidence reconciliation for existing research proofs. It adds no Lean proof, changes no theorem, and makes no claim that Erdős 1052 or a registered parent target is solved.

## Verified outcome

The completed [Windows run 48181665202](https://github.com/tharunekam/math-work/actions/runs/48181665202/job/147885944088) checked the original 133-prime exclusion argument and the expanded four-prime-support argument. Its setup, original, and expanded stages all passed. We independently authenticated all 35 command records and every associated raw log digest.

The ten prepared original modules and five expanded modules each compiled with `-j1 -DwarningAsError=true`, with empty diagnostic logs, and each produced one exact `leanchecker.exe -v` replay of the intended module. The four original and three expanded public theorem axiom reports contain precisely `propext`, `Classical.choice`, and `Quot.sound`.

The separate [Linux check job 147884809278](https://github.com/tharunekam/math-work/actions/runs/48181341213/job/147884809278) also passed. Its four pure source digests, three published object digests, 16 named axiom reports, empty compilation logs, and three nonverbose kernel-check commands were authenticated. The sibling `prime` job 148358473481 failed during **Set up job**, before its mathematical commands executed. Therefore the overall Linux workflow remains a failure; it does not supply a Linux verification of the full finite-bound argument.

## Mathematical scope

The original result excludes each of the 133 primes at most 4096 that are 1 modulo 8 as a divisor of the odd half of the binary exponent, when 3 divides that half-exponent and 53 is the unique repeated odd prime. The expanded result allows repeated odd primes among 23, 41, 53, and 97. It also verifies the residual alternatives 2657 and 3761 without assuming 13 divides the integer, and excludes their squares and their product from the odd half-exponent.

The exact audited names are preserved in [authentication.json](authentication.json). These are research helper theorems with their original hypotheses. This packet is not an acceptance from upstream `tools/check.sh`, is not a registered submission, and does not discharge the open root problem.

## Source and compiler authentication

The Windows harness is pinned to commit `352f6bb638fc7af6996da7d6968f80c5906fcc7c`. It replays original sources at `0d3313fc97013b02f05cfcb4fd1f95a53d9a212e` and expanded sources at `cb3ebbbcf733e580193808923dcdd887cfe01427`. The existing authors retain all proof credit. This session supplied the receipt authentication.

We independently recomputed the Git blob IDs of all 18 input source files and reconstructed all ten original prepared modules. Every reconstructed SHA-256 matches the original receipt. The preparation preserves selected canonical definition and theorem bodies while selecting imports; these prepared modules must not be described as a full build of the unmodified canonical project. All five expanded module digests match their hosted receipt. At shared claim commit `74423deedb76c29886ff56c11e84ecb781efb034`, the current expanded source blobs are unchanged from those hosted inputs.

The compiler is the official native Lean 4.33.1 release, revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The Windows loader checks the release archive's byte count and SHA-256 before extraction and does not modify the compiler. Formal Conjectures is pinned to `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. All nine package revisions in the setup receipt match the independently retrieved Formal Conjectures manifest.

## Permanent evidence

| Archive | Artifact | Bytes | SHA-256 |
| --- | --- | ---: | --- |
| [windows.zip](windows.zip) | 16293892806 | 15,669 | `4c795975b479e10296ede2f8aa4894d231046a172054e195dfd71ab859ba3f0b` |
| [linux.zip](linux.zip) | 16293842173 | 2,427 | `54bc66aab8483854d37e750a871d9bbed1f390c56f64cde5f2335562131a13ff` |

Both raw ZIP digests agree with the authenticated GitHub artifact API and original upload-job logs. The ZIPs preserve all 38 Windows and 12 Linux members. The exact raw job logs are in [logs](logs); source-bound workflow and preparation scripts are in [workflow](workflow). Readable copies of the stage receipts and axiom transcripts accompany the raw ZIPs.

The 725,322-byte Linux compiled-object artifact 16293572277 was independently downloaded and checked against SHA-256 `3e472d3fee75c8c578b087a1dbab9e024898e0057a8b84c89f0abef08fd3cef1`. All three published object hashes match; the fourth object's hash is also recorded in [pure-object-authentication.json](pure-object-authentication.json). The object ZIP is not duplicated here. No compiler or kernel replay was run in this session; the authenticated replays are the completed hosted runs.

## Reproduce the evidence audit

Run `python audit.py` beside this README. It verifies the two archived ZIPs and retrieves the immutable public source references in [source-manifest.json](source-manifest.json). For an offline source cache, supply `--source-cache source-data.json`, an array of manifest records with an additional exact UTF-8 `content` field. Supply `--pure-objects /path/to/downloaded-artifact.zip` to recheck the compiled-object bytes as well.

The audit used that optional object ZIP during this reconciliation and exited zero. It checks archive identities, each required command and exit, empty strict-compiler logs, exact verbose replay targets, every named axiom report, prepared source reconstruction, source digests, and published object digests. Its generated report is [authentication.json](authentication.json). The separate [evidence-bindings.json](evidence-bindings.json) pins the archived workflow sources and raw job-log bytes.
