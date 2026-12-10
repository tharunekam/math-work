# Four-range reduction: verified conditional implication

[Hosted run 48451343753, group 0](https://github.com/tharunekam/math-work/actions/runs/48451343753/job/148828056292) at harness c40447aba6f97e4a99d3c8ff96ea14d4e460b3be passed the unchanged canonical stock checker, a second native compilation, and independent standalone kernel replay. The corrected search path resolves the earlier import shadowing failure.

| Phase | Exit | Elapsed seconds |
| --- | ---: | ---: |
| Canonical checker | 0 | 335.605 |
| Native compiler | 0 | 23.267 |
| Standalone kernel | 0 | 14.347 |

The reducer source SHA256 is 96fdc77d56b8152eb3e296fbe0f9ed2e00df4024b5dc898dc4f02233053fcb07. The native object SHA256 recorded by the runner is dd0fb2f38d1bada293eb251e50d9b95bc30e20494b49e489ca2a224c13dab258. The final named theorem uses exactly Classical.choice, Quot.sound and propext.

## What the accepted theorem establishes

The exact target is `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2`. The accepted reduction theorem is `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.main`. Its four hypotheses are:

1. `E107Window e107DispatchCase 0 256`
2. `E107Window e107DispatchCase 256 256`
3. `E107Window e107DispatchCase 512 256`
4. `E107Window e107DispatchCase 768 222`

These cover [0,256), [256,512), [512,768), [768,990). The implication is verified, but the four premises are separate numerical proof obligations. Their files are included as candidate inputs, not accepted proofs. No upstream filing or registered H2 proof is claimed by this record.

## Independently authenticated evidence

- [Original GitHub ZIP](group0.zip), artifact 16359752612, 161567 bytes, SHA256 5c10ac73df41c32a05154377b0365de053848b7842293a65a23d3be6194c0727. It includes the exact five staged source copies and stock verdict.
- [ZIP authentication, exact verdict and all three commands](archive-audit.json). The digest and size were recomputed on the downloaded bytes. The five expected source hashes, lint outcomes, command logs and identities were checked separately.
- [Decoded hosted log](group0-job.log) and [independent 15-check log audit](log-audit.json). This second audit quotes the upload digest from the log. The separate downloaded ZIP audit above recomputes it.
- [Previous failed independent replay, original checker acceptance and cause](../repair-v2/AUTHENTICATED.md). The reducer source is identical; proof-leaf imports and standalone import search paths are repaired in the corrected run.

Each record applies to the named source, harness and pinned canonical snapshot. Source acceptance on a current clean submission branch, together with verified proof children and fresh filing clearance, remains a separate publication gate.
