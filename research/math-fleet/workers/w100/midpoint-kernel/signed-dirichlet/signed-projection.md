# Paired midpoint coefficients

The four original public arithmetic theorems now import together. They give the ODE and endpoint equations for both signed paths, the three-term quartic midpoint and the full twenty-seven-term sixth midpoint.

For a forcing term at time power `k`, integration and evaluation at zero multiply its coefficient by `(0^(k+2) − 0^((k+2)%2)) / ((k+2)(k+1))`. Pairing matching tree and power entries across the two signs cancels terms before coefficient collection. The Lean proof establishes this evaluation identity for arbitrary input lists. It then checks the exact three and twenty-seven coefficients against Jones’s original tree expressions and transports that check back to `midpointCoefficient`.

| Order | Force terms per sign | Nonzero paired contributions | Distinct result trees |
| --- | ---: | ---: | ---: |
| 4 | 9 | 5 | 3 |
| 6 | 121 | 59 | 27 |

`signed-projection-modules.tar.gz` contains the exact source modules used in the fresh four-theorem import, a shell replay and Jones’s MIT license. Extract it into an empty directory, change into that directory and run `sh replay.sh`. The expected Lean commit is `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The complete timing and axiom readbacks are in `signed-projection-verification.json`.

JD Jones supplied the original definitions, force tables and geometric coefficients. W100 proved the weight projection and paired normalization. The two boundary theorems use the universal Dirichlet result with W165’s scalar lemmas.

The 48,128-byte `VerifiedSignedCoefficients.lean` is the self-contained form. It compiled in 119.624 seconds, and a separate process imported all four public theorems in 1.231 seconds. Both processes exited successfully. To repeat that audit, run the following commands in this directory.

```sh
lean -j1 -s 65536 -o VerifiedSignedCoefficients.olean VerifiedSignedCoefficients.lean
LEAN_PATH=. lean -j1 -s 65536 --stdin < VerifiedSignedCoefficientsAudit.lean
```
