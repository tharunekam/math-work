# Actual endpoint-code regularity certificate

Session `sess-20261211-2243-7759`. **Verified and released:** hosted run
[48900531086](https://github.com/tharunekam/math-work/actions/runs/48900531086)
at exact source commit `f12f9a289b66972424d615f2615b04e5851b3aaf` passed the full
native gate. The independent offline authenticator accepted all 33 zero-exit
commands, 13 strict compiles and target kernel replays, 12 exact source modules,
33 object/companion files, and 23 standard-only reports (19 declarations plus
four separately restated signatures). The full original artifact is retained.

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


## Final evidence and preserved attempts

The complete original ZIP is `run-48900531086/original-artifact.zip`, SHA256
`f6331d428554e6564815e3f5dc362e6c6c347388010b50c851addf55b6575c51`.
The original receipt SHA256 is
`c7d95dd2032b57a4bbb6f4dfcf566606828314db531df2c7c55f988914bf1a47`;
the independent accepted review is `reviews/run-48900531086.json`, SHA256
`90d8a61d5ee6e3a84219362e59ea08d259490f039c76e80665d3fcfa280259fc`.
The three new modules and signature compile have empty diagnostics; genuine
older dependencies retain their intentional printed audit output, with no
warnings or errors in the strict compiles. Every recorded stderr is empty.

`authenticate_hosted.py` independently checks immutable Git/source bindings,
exact flags and command order, all raw streams, source/object inventories,
precise replay messages and complete named axiom reports without running Lean
or the archived driver. Nineteen rejection/parser controls are retained under
`reviews/`. The accepted source, manifest and signatures are byte-identical to
b88a43d7221b16a418e3092a1d6753304579b126; only the report parser was repaired.

Two earlier original archives stay under `attempts/`: run48898327850 is an
actual failed product compile; run48898948528 has all native exits zero but an
original failed harness parser. Their failed classifications remain unchanged.
The final successful run supplies the complete accepted receipt.

All three exact owned scopes are released. The session's finite support work
now totals 104 named public lemmas (47 foundation +38 finite bridges +19 actual
code). The four signature wrappers are not extra mathematical results. This
is not a leaderboard count or completion of the registered target. The
critical-profile contradiction, analytic isolation and root remain open.

Independent addendum `reviews/run-48900531086-addendum.json` (SHA256
`2470ffda526280bebbd079ad816fb3af78043b7cbc8c4540314beb1ce8307b9f`)
confirms all12 source snapshots, manifest, signature and generated audit bytes
match both proof commits; all33 object members are byte-identical to the
preceding native-success/parser-failed run. All118 archive members authenticate.
