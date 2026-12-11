# Actual endpoint-code regularity certificate

Session `sess-20261211-2243-7759`. This packet initially records complete
**candidates awaiting the genuine Mathlib compile/kernel gate**. Candidate source
inspection or a pure-Std partial check is not acceptance of the full assembly.
Only a later exact-source native receipt with all zero exits can close the claims.

The three owned modules contain 19 named public declarations:

- `EndpointFinsetBridge7759`: 13 exact representation/recurrence equalities.
- `EndpointProductBand7759`: a positive endpoint cell, the resulting two marks,
  and the actual-code count-times-aggregate bounds.
- `EndpointRegularityCertificate7759`: a denominator-cleared finite square
  inequality, its dyadic specialization, and the original-code certificate.

The original W906 `EndpointTriangle`, `DyadicMass`, and `EndpointScale` sources
are immutable inputs. Their definitions and proven estimates are reused with
attribution. The List statistics, original finite sets, and cumulative recurrence
are related by proved equalities; no transport assumption replaces the proof.

Writing `F_j=count b j`, `C_j=aggregate b j`, and `S_j=value b (4^j)`, the
product theorem assumes original consistency, j>0, `4^(j-1)<=m*S_(j-1)` and
`S_j<=M*4^j`. It concludes `4^j<=2*m*F_j*C_j` and
`F_j*C_j<=8*M*4^j`. The required `F_j>=2` is derived from the positive previous
endpoint sum, which supplies two distinct original marks. It is not an extra
premise.

For start>=1 and start<=K+1, the actual mean bounds at every included scale
give, with len=K+1-start and the exact before-start numerator B,

```
4^K * len <= 2*m*(C_K^2-B^2)
C_K^2-B^2 <= 16*M*4^K*len.
```

Empty intervals remain included. All operations are on natural numbers;
the lower bound retains the denominator as a multiplier and introduces no floor
or rational cast. This finite conditional regularity certificate does not prove
the remaining critical-profile contradiction, registered H2, or Erdős1191(i).

## Hosted verification

`inputs.json` binds 12 exact source modules, the four separately stated signature
contracts, and the current upstream toolchain pins. The canonical metadata was
re-fetched at commit `3d9431fe7cbe186d3e91a5db124e497763731411`; its Formal
Conjectures pin remains `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, which uses
Lean4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The dedicated workflow downloads the official Lean archive and verifies its
published SHA-256 before installing it. It obtains the exact genuine Mathlib
cache, compiles every source synchronously with warnings as errors, and invokes
stock `leanchecker -v` separately on each produced target module and the expected
signature module. It performs a complete named axiom audit of all 19 owned
declarations plus four signature contracts. The allowed axiom set is only
`propext`, `Classical.choice`, and `Quot.sound`.

Each original command, full stdout/stderr, exit code, source snapshot and actual
compiled object is retained. Objects are archived immediately after compilation
even if a later check fails. The receipt records targeted module replay over
genuine imports explicitly; it does not claim to rerun every imported Mathlib
declaration. `stock_verdict` stays null because this is research support, not an
official registered-target submission.

No original source is modified, no canonical theorem is sliced, and no placeholder
or custom axiom stands in for an import. Any failure must remain recorded and be
fixed against its actual diagnostic before a fresh native run can be accepted.
