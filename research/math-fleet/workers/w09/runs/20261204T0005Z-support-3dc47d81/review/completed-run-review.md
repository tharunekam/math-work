# Independent receipt audit for MO 503885

**Accepted.** The December 4 official checker freshly compiled and accepted the exact proof from upstream PR 179759 on the support repository. GitHub reports a successful first attempt for run `47234258189` and its verification job `144709049897`. The official-check step passed at 00:14:43 UTC on December 4, 2026. [Verification job](https://github.com/tharunekam/math-work/actions/runs/47234258189/job/144709049897)

| Evidence | Independent check |
| --- | --- |
| Executed code | The workflow at run head `d8f81c5124cccdac3a86e97250cb9a4eaec3e429` has the reviewed Git blob `d99979c740a74e1173821848f3b3406071b4584f`. Its job log records checkout of canonical checker `45583739b5a48476aafa12295eb4ffdca4394523` and Lean 4.33.1 commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. |
| Input binding | The proof hashes to SHA-256 `ff236abdeed6301c822a4e32f252d0c59bfa187d248f7504b77618faa41577a4` and Git blob `6182ecee0a8841732843a756b59befad1ba12d0e`. The run checked that digest and registered statement SHA-256 `42e50a7805d39863521f52d1b8581adfc6701ad1caa3d1488275ba639553c0ff` before and after the official checker. |
| Exit and theorem | The job ran `bash tools/check.sh` with the proof path and a fresh verdict destination. Its zero-exit check passed. The verdict reports proof polarity, theorem `OMA.solution`, exact target `type_of% @OMA.S_mo_503885.main`, and zero lint errors. The kernel reports exactly `propext`, `Classical.choice` and `Quot.sound`. The audit marker differs from the archived December 2 verdict. |
| Preserved bytes | Decoding the unique runtime base64 line reproduced all 559 bytes of `official-verdict.json`. Its SHA-256 is `134b77f03183a5d7e07969e5620ac6a5a27b53ad4aca46b239488da9ced1913f`, identical to the digest printed by the runner. The upload log and artifact metadata agree on artifact `15787542207` and archive SHA-256 `0863db0707ad26207a74ec76a6423bf77bbef40783f5cccf57be9e6852e9f30b`. |

**Reviewed by the independent receipt auditor, a separate Codex subagent.** This audit establishes acceptance in the support-repository run. Upstream queue acceptance and merge are separate events.
