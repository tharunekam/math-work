# Full midpoint theorem verification

The exact registered statement `OMA.S_arxiv_2609_07551.main` passed Lean's kernel on December 5, 2026 at 22:07:34 UTC. The checker reported acceptance with `propext`, `Classical.choice`, and `Quot.sound`. This run used a 1,283 KiB per-problem source allowance. [Verification run](https://github.com/tharunekam/math-work/actions/runs/47551785522)

## Source and credit

JD Jones supplied the Euclidean midpoint rigidity proof under the MIT license. The original development is pinned at commit `4929a3c843e8b8c2905581575d9d5644694e0c79`. The catalog adaptation supplies the registered tensor and closed-endpoint interface. The assembled source retains the original copyright and license. [Original development](https://github.com/JD-Jones-ASES/EuclideanMidpointRigidity/commit/4929a3c843e8b8c2905581575d9d5644694e0c79)

The assembled proof contains 1,312,985 UTF-8 bytes and has SHA-256 `7bbd09343fc7fb6f4d70a9b2549b7024c7271bff10a2ed48829f63934b2f3fa9`.

## File allowance and submission status

The run first checked the standard 512 KiB allowance and confirmed the rejection `file larger than 512 KiB`. It then added the single entry `arxiv-2609.07551 1283` to `tools/large_proofs.txt` in the verification checkout. The checker accepted the full theorem with that entry. Maintainer approval of this allowance remains pending.

A 22-file decomposition also follows the standard 512 KiB per-file allowance. Its eight reductions and fourteen proofs total 4,965,926 UTF-8 bytes, with a maximum file size of 519,856 bytes. Its current kernel checks remain pending.

## Reproducible verification

The run pins the catalog checker at `02554452c026a5260138a37543de67b8a1b8b1ab`, the formal environment at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. It uses Lean 4.33.1, kernel commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

The checked statement has SHA-256 `6ff69146b8232d6ce33ae69660e924161939da1538c892e91a657b3f6ff2db5a`. The check completed in 13 minutes 11.84 seconds with peak resident memory of 12,680,952 KiB.

The result archive contains the verdict, checker log and trace, the proposed allowance patch, resource measurements, and pinned inputs. Its ZIP SHA-256 is `3d99e454a97ee5085fb60fab05f239417edf99878cce98961713ec918bf3b261`. The accompanying `verification.json` preserves the final checker verdict and reproduction metadata. [Verification artifact](https://github.com/tharunekam/math-work/actions/runs/47551785522/artifacts/15955636997)
