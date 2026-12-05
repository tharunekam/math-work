# An exact rational relaxation through row 4382

Nine finite sets give a convex combination of ordered representation counts satisfying the finite `e66-log2-v1` envelope for rows 64 through 4382. Each of the nine sets violates at least one of those bounds. Their average membership vector has 98 nonbinary coordinates, so this is a relaxation of the finite Boolean problem.

Let the nine sets in the data file be $A_i$, in their recorded order. Their integer weights are $8,4,4,5,12,4,4,38,8$, with sum $87$. Each set is specified by deletions and additions against the H4382 reference certificate. For each row $n$, the checker forms $m_n=\sum_i w_i r_{A_i}(n)$ using direct counts of ordered pairs. It verifies $87L_n\le m_n\le87U_n$ on all 4,319 rows. Equality holds on the lower boundary in 332 rows and on the upper boundary in 253 rows.

The averaged membership is $p_j=\sum_i w_i\mathbf{1}_{A_i}(j)/87$. The first index at which the nine sets disagree is 3760. Every pair with sum at most 4382 therefore contains at least one coordinate where membership is common to all nine sets. This yields the exact identity $\sum_{a+b=n}p_a p_b=m_n/87$ on every checked row. The replay verifies this identity independently by squaring the integer polynomial with coefficients $87p_j$ and extracting its coefficients with carry-free digits.

Run from the search directory with Python 3.

```sh
python verify_rational_mixture.py intermediate/horizon-4382.json relaxations/horizon-4383-rational-mixture.json
```

The replay checks the source certificate’s SHA-256, reconstructs all nine sets, reports their individual failing rows, and exits with status zero only after both calculations agree.

| File | SHA-256 |
| --- | --- |
| H4382 reference | `db3db915742f778658770dbd13527932908fa90de2734c62a1fb78c179a7f447` |
| Mixture data | `b11152a849a2d84b690dbe2175f06be5d1ec03c07418e3bf68a115106497fbe4` |
| Replay program | `011953a4ee241d1a7b77b73beb2a076557987cb01d68695bf275f654d7d563bc` |
