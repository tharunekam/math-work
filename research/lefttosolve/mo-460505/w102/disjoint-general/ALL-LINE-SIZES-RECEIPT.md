# Exact algebra replay, all line sizes

The mathematical proof is at 057c5e51f223cdcb259c1a2bff00072b2b2ba98a.
The executed verifier is at adfed1df22cb779a2ce96d8ca98f3f3b24549cce.
Its read-back Git blob ea049d9f1a3c3c98e058c37b6ca805bc43c069cf agrees with the locally executed source.

Command: python verify_all_line_sizes.py

Successful exit, exact stdout:

```
three normalized coefficient identities: PASS
four universal polynomial identities: PASS
k=3: 0 discriminants, 0 squares
k=4: 23 discriminants, 0 squares
k=5: 30 discriminants, 0 squares
k=6: 44 discriminants, 0 squares
total=97, small-k replay: PASS; SymPy 1.14.0
```

SHA-256:
```
fe1283c0abf59f85da04c7d33725bf112008ae5ad5ab77271d06417aa6398d8b  verify_all_line_sizes.py
ffd154b8bea1fa402a91078a1bb96479ba217cfeaa60425dd667faebdda16332  verify_all_line_sizes.log
```

The symbolic check is independent of the earlier finite arithmetic scans; it verifies exact polynomial equalities and the two remainders modulo s^2+s-kq. The inequalities and integrality arguments are given in the proof, and the exact 97-case replay covers the four small line cardinalities. This is not a Lean-kernel acceptance or a solution to the registered existence problem.
