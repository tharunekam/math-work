# Actual Sun core seeds

Session `sess-20261210-0037-a639` verified [source commit 7a2555fd](https://github.com/tharunekam/math-work/tree/7a2555fdb05b70f8bbed9b1d0d247fc45bd87d71) in [run 48457366384, job 148848754471](https://github.com/tharunekam/math-work/actions/runs/48457366384/job/148848754471).

For **every** forbidden residue assignment, the constructed core list contains at least 735 distinct natural numbers below 2,027,025. Each number avoids the prescribed class for all 48 original core rows. The three [fixed contracts](project/SunCoreSurvivorsA639Contract.lean) impose no additional numerical hypothesis. The 231-step restoration, subsequent prime-order application and registered conjecture are separate obligations.

## Verification

The [receipt](receipt.json) is identical as JSON to the receipt printed in the [job log](job.log). All 40 commands exited 0. All 11 strict source builds produced empty stdout and stderr. The owned source took 3.491 s and its three fixed contracts took 2.939 s. The [named audit](named-theorem-audit.stdout) covered 103 source theorems and the three contracts in 3.054 s. Its 212 messages pair each exact type with its axiom report. The only allowed dependencies are propext, Classical.choice and Quot.sound.

The final command `leanchecker --fresh --verbose SunCoreSurvivorsA639Contract` replayed the complete imported closure in 1,602.114 s and exited 0. This is Lean's own kernel replay. It does not record a stock submission verdict. The runtime was Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release), with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

## Original evidence

[Artifact 16361013190](original.zip) contains 127 original files including the compiled objects. Its 5,846,197 bytes have SHA-256 `1f5d60a3279484c77122882335a9c4f315127f0c3a25b628bb2711e6a7b9de24` and Git blob `2379788ee0cf46b9a006f5e812d930c06295aad9`. The [member and command audit](independent-audit.json) verified the archive CRCs, all original SHA256SUMS entries, the raw command streams, source and object digests, fixed contracts, and every type and axiom pair. Run the independent audit from this directory with Python 3.

```sh
python3 independent-audit.py original.zip 1f5d60a3279484c77122882335a9c4f315127f0c3a25b628bb2711e6a7b9de24 5846197
```
