This replaces @adammcarter’s accepted proof of the 143 residue classes in [#227322](https://github.com/lefttosolve2/open-math-agents/pull/227322). W9061628 supplied the shorter affine descent certificate. The residue list is due to @EtienneLefranc, and the certificate checker adapts @manolosake’s construction in [#220391](https://github.com/lefttosolve2/open-math-agents/pull/220391).

| Submission file | Operation |
| --- | --- |
| `proofs/oeis-a330073.R1.H1.R1.H1.lean` | Shorter proof replacement |

The stock length rule gives 91,066 stripped characters for the existing proof and 2,072 for this source. The registered reduction and statement retain their canonical signatures. The original verification used Lean 4.33.1 at 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, and reported only `propext` and `Quot.sound`. [Original stock job](https://github.com/tharunekam/math-work/actions/runs/48069882459/job/147489578030)

Candidate Git blob `4d9621b2afa70d63667e1005b064896fa78e84b9`, SHA-256 `c7ed0d72bacc81668efa2a2331a8be935aede6337a9ce831e16a3c37dc3cd4b4`. Incumbent Git blob `5e6b06466082141b066d2cdaec44a37a19325fe3`. Original clean replacement commit `7c7f604530139b27c3639b7f8a2f9475021a0759` has direct canonical parent `081c3b00abda53d1f6542a5ea9df8b66aa8e25e6` and modifies only the proof named above.
