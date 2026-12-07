# Pinned insertion and rank-obstruction receipt review (2026-12-07)

Run [47729321354](https://github.com/tharunekam/math-work/actions/runs/47729321354), job 146334813253, original [archive 16077213827](https://github.com/tharunekam/math-work/actions/runs/47729321354/artifacts/16077213827).

Independent local review of the downloaded ZIP: SHA-256 `551e0b25860a6f61cb36d57e188d5d940b9aa15b9116c461c79f0541c7adedd0` matches the original uploader; all 414 entries passed CRC checks. All 16 original source SHA-256 and Git blob hashes were independently recomputed, and all 16 current W9061565 Git blobs matched (see below). The 11 input hashes in shard-checked.json and the driver hash `7993adbf7c70f9ecfa56b4f411a56fa4316a0c787484da095de9097af96b59ea` also matched. Pinned source 857a465c521eb37b1e6c3ab001a48a03d139847a; Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6; Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

All 185 shard-process logs are warning/error free; shard-check.exit = 0. The five subsequent ordinary-module exit receipts are all zero. The four generated, sharded variants are H11InsertionLower, H11CrossData, H11ExceptionalDifferences and H11InsertionUpper; the other 12 are original modules. All 70 requested declarations have actual axiom reports in axioms.txt, with subsets of propext, Classical.choice, Quot.sound. In particular H11Complete.original_isSidon, H11Complete.finite_horizon and H11InsertionUpper.minimum_deletions also appear in the successful separate nine-declaration shard audit.

The aggregate check.exit = 1 because Audit.lean:5:0 rejects pp.width. The existing repair in this PR removes that obsolete option. No clean aggregate verdict yet; no compiled .olean binaries in the archive; no root proof, owner change or publication. The verified finite insertion theorem is about the particular ruler, not all infinite Sidon sets.

| Original source | Recomputed Git blob, matched current worker |
|---|---|
| H11Obstruction | 3d589ff1df2f57c1f0b5c4e81963aaa2c306821d |
| H11InsertionPacking | ac1123733ff1f7bcfa2f2d20e6c931c98ffb6446 |
| H11InsertionLower | e4b292e5cda695a1f65686c30a36d2da8450c91f |
| SidonInsertion | 7a9f7e50711f70b06627033d434bfbb02b3ef87d |
| RuzsaDecoder | 60a1b5164de94005a772f082d8bfe3c87e6f225b |
| H11RuzsaData | c23bc19638c505ef82cdfbaf69731e9e2629caee |
| H11RuzsaCore | 7366e0739f16b83addbf8232475b170cebe6c511 |
| H11CrossData | 8776be1d71b1069a1f5d5ea30136881d17273963 |
| H11ExceptionalDifferences | eaee6593c60fdfddeb1277044b76819525d6f56b |
| H11CrossExclusion | 82ede3778ffa5efa25b3d43d809dde81626f84e2 |
| H11Complete | 580fe765eb63383d379fc3589a8cc6c9e2aa8e75 |
| H11InsertionUpper | 5913cc29ee82e8e76d9a042b2b223bab5cde24b7 |
| RankPrefixStabilization | 6b82681a87d5b4fe92aab1e4640aa338d4c9273e |
| RankPrefixObstruction | fcfcf46b0a2a58742dde027eafdb689acfbba7a1 |
| RankLexObstruction | 8c3da23ad0c8ea280c6a0d7d600691d6e61096f6 |
| RankExchangeObstruction | 1c1f8cbdc743e2f87289731e24b50b7b9151d171 |
