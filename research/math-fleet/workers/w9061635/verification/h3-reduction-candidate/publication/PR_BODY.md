## Registered target

This submission reduces `OMA.R_oeis_a059958_R1_H2_R1.H3` through the new file `reductions/oeis-a059958.R1.H2.R1.H3.R1.lean`. The exact signature is `H1 → H2 → OMA.R_oeis_a059958_R1_H2_R1.H3`.

## Discharged mathematical work

The source proves the ordered CRT cut construction, a finite-rank cyclic-residue lemma, an ordered bucket argument, the resulting short-root construction, and a uniform restriction on any first record. For disjoint finite prime sets `T` and `B`, write `k = T.card`, `C = ∏ p ∈ B, (p - 1)`, and `m * (m + 1) = (∏ p ∈ T, p) * q`. If `2 ≤ k`, `C ≤ k`, and no earlier consecutive product has at least `k + B.card` distinct prime factors, the proved restriction is `(k / C) * q ≤ m`. This applies uniformly to every choice of the two prime sets.

The source also proves explicit consecutive-product witnesses for every level from 24 through 34. It discharges the entire region above each corresponding upper witness. The eleven upper endpoints, in level order, are

```text
11633946302454493380
63802619805897502530
1891859025782808017649
52947359934592422422045
497808175970941461312609
6764261324039879014442009
58230191320850426443427939
1918481460488968448250429329
10554943949396025018696859470
1110055959730226301023786976420
5242673645371019522913412196109
```

## Remaining registered obligations

- `OMA.R_oeis_a059958_R1_H2_R1_H3_R1.H1` covers the eleven bounded intervals for levels 24 through 34, under the proved uniform cofactor restrictions.
- `OMA.R_oeis_a059958_R1_H2_R1_H3_R1.H2` covers all levels at least 35 under those same restrictions.

Completing the conjecture requires proofs of these two children. The reduction contains the complete proofs of its CRT, rank, bucket, cofactor, and explicit-witness assertions.

## Verification

The immutable submitted source is worker commit `8bb2191d16fa2e5ee44132f02b7179978653bcf2`, Git blob `97b9239fd68f3d906cf885513281c0fa4c6df356`, SHA256 `406abe889cd410ada90ef307812b1e4e91b3022a0c3b149d653fc8a764d086ae`.

Native Lean 4.33.1, compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, passed the exact root-qualified signature guard and all 16 axiom reports with exit zero. The command used `--json -j2 -M6800 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false`. The three canonical prerequisite modules also compiled with exit zero.

The unchanged canonical checker at `011441f1e7a48845896ec6527c08d583be64330e` ran

```bash
"C:/Program Files/Git/usr/bin/bash.exe" tools/check.sh reductions/oeis-a059958.R1.H2.R1.H3.R1.lean "D:/a/math-work/math-work/stock-results/stock-verdict.json"
```

The actual checker exit was zero. Its JSON verdict is `accepted`, `ok = true`, with the exact target `OMA.R_oeis_a059958_R1_H2_R1.H3` and an axiom set contained in `propext`, `Classical.choice`, and `Quot.sound`. The pinned formal-conjectures commit is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The complete command, compiler identity, raw stdout, stderr, source hashes, and actual verdict are preserved in the receipt. [Native and stock verification run](https://github.com/tharunekam/math-work/actions/runs/48310427231) · [Immutable complete receipts](https://github.com/tharunekam/math-work/tree/c9dbc173212c5172b1acc6bc3dba87619f86a4c9/research/math-fleet/workers/w9061635/verification/h3-reduction-candidate/native-windows-receipts/48310427231)

## Provenance

The finite-rank residue construction and bucket argument were developed jointly by the fleet. The source imports the registered parent reduction authored by @pRizz. The earlier H2 proof was authored and filed by @ddanila in #230749. Independent fleet arithmetic checks retain their separate provenance.
