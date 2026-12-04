# Signed gate assembly — isolated source repair V2

This packet repairs the single compiler error observed in actual signed V1 run
47265903145, job 144816319913, head
8f7fbbdefa7b5d1cae2e74b06d4c4b1324b174ef. Its exact raw receipt is 20,622 bytes,
SHA-256 6e6faefa2cecef689fae2c4e992142c8d33c0a27ca5d927474f7f7df2f88e056.
Four dependency sources compiled and contributed 43 allowed reports to the
successful partial audit. The complete five-module request correctly failed.

The compiler rejected field notation at line 59 because the induction tail
`rest` has inferred type `List (Literal α)` and there is no `List.eval` field.
The repair replaces that one tail expression with the explicit call
`CNF.Clause.eval (fun i => literalValue assign (substitution i)) rest`.
The pinned Std declaration takes the assignment first and the clause last.
No other source bytes change. All eleven statements, definitions, literal data,
imports, axiom prints and the concrete repeated-input example remain identical.

Corrected source SHA-256:
476a78faecb4e67ba4836b6d0e5242750a40ddc5f885eaef35294283cf1e91db
(10,535 bytes). It remains uncompiled until an actual hosted result is observed.
The previous source and manifest, exact diff, genuine false receipt, pinned API
source, and unchanged concrete example are retained for review.

The source proves signed substitution and local conjunction assembly. It does
not supply weighted telescoping, fresh auxiliary extension, complete network or
physical input semantics, a finite refutation, or an official target theorem.
The prior source and all hosted packets remain frozen. No Lean, solver, network,
Git write, runtime-control rerun or hosted launch occurs during this repair.

```sh
python3 -B c3333-signed-gate-assembly-review-v2/verify_static.py --check-manifest
```
