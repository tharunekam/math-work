# Exact structural compression audit

This packet supplies exact rational affine consequences for the current maximum-independent-set case `A=37895=N[11]`. It is research evidence, not a complete proof of the target or a new Lean-verified declaration.

## Useful case simplifications

Because every neighborhood is one of the 30 maximal independent masks, the assertion that A has maximum independent mass makes the 16-way high-degree disjunction equivalent to `mass(A)>13601/40000`.

Write alpha = mass(A). The exact sparse dual certificates include:

- w14 <= 3 alpha - 1.
- w14+w15 <= 6 alpha - 2.
- w8 <= (4 alpha - 1)/3.
- w9 <= (7 alpha - 2)/3.
- w9 >= 13/12 - 3 alpha.

Two bounds have especially short finite graph identities:

`sum_{v=8}^{13} degree(v) = 2*sum_i w_i + w14+w15`.

`degree8+degree10+degree12+degree14-degree15 = sum_i w_i+w14`.

The second uses the existing ordered balance degree14 <= degree15. Normalization and the maximum-neighborhood bounds then give the displayed consequences.

The 26 distinct alpha-parametric certificates were extracted from exact optimal LP duals at alpha caps 7/20 and 9/25. Moving the cap multiplier to the left proves each affine inequality without retaining an alpha cap premise. Every coefficient and constant identity is checked using Python Fraction. The certificates use only sum normalization, core/balance and the 29 case maximum comparisons; no C5, Mantel, motif or learned-cell assertion is used in these consequences.

For alpha <= 7/20, exact coordinate upper bounds are:
`[1/10,3/20,3/20,3/20,3/20,1/10,3/20,3/20,2/15,3/20,3/20,3/20,3/20,3/20,1/20,1/10]`.
Vertices 8,10,12 have lower bound 1/120; vertices 9,11,13 have lower bound 1/30. All other coordinate lower bounds remain zero.

The unrestricted closed scalar relaxation in this case permits every coordinate to range from 0 to 1/5. Thus its unconditional unit inequalities alone give no smaller fixed coordinate cap. The complete primal/dual evidence is in `full-report.json.gz`.

## Symmetries and limitations

An exhaustive adjacency-preserving bijection search finds exactly four graph automorphisms, with 11 orbits on the 30 maximal independent sets. Preserving core255 and both ordered outer-balance masks leaves two automorphisms and 17 maximal-set orbits; the A37895 orbit is {34104,37895}. However, two of the current pair-positivity assertions and many selected learned cells are not invariant under the nonidentity balance-preserving automorphism. Therefore neither an 11-case nor a 17-case reduction of the complete current assertion set has been proved. Degeneracy handling and witness/cut transport would be required.

The independent optimum 21/62 and its positive neighborhood certificate were rediscovered during the audit, then found already present in the worker as `certNat` and `exists_neighborhood_ge`. No further work or novelty claim is made for that base inequality. Its unique optimum is recorded only as audit context.

## Reproduction

Place `audit.py`, `structural_scalar_driver_input.py`, and `extract_alpha_certificates.py` together. Run:

```sh
python3 audit.py
python3 extract_alpha_certificates.py
```

The scalar driver input is immutable blob 2ee07c9c2afa8e059200669b3526a16ce1eb621a. The audit reads its literal embedded assertions with Python AST; it does not execute its MILP or network routines. It weakens strict unit inequalities to closed ones for LP bounds and never selects an unproved disjunct. SciPy proposes primal/dual solutions; rational feasibility, dual signs, reduced costs and objective equality are checked exactly before recording any bound. SymPy checks the recorded exact matrix rank.

The full report SHA256 is 7594e4261fa9f7b1eebdf761da5744b897a77e80acb09bc676aa62d77b46fd67 (258561 bytes); the deterministic gzip SHA256 is 84e1868bdfbffd00a28aa1efd767c2398c068840cd09fa354f9e506e72f6f043 (10741 bytes).
