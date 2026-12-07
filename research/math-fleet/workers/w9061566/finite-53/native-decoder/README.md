# The integer certificate for a 53-element capped additive basis

The proposed theorem `Erdos28.Sparse53.Cert53.cap7_card_le_52` in `FiniteCap52.lean` concerns a finite set $T\subseteq\{0,\ldots,328\}$. If every sum through 328 occurs and every sum has at most seven ordered representations, it concludes $|T|\le52$. The size-53 calculation combines with the earlier size-at-least-54 theorem. It does not assert that a 52-element example exists.

## Exact arithmetic

For $a\in[0,328]$ write $x_a=[a\in T]$. For a sum $s$ write $r_s$ for its ordered representation count and $z_{s,j}=[r_s=j]$. The remaining coordinates are $d_h$, the count of pairs at positive distance $h$, and $d_h^2$. Counting additive quadruples by sum and by signed difference gives the exact objective

$$
-\sum_s r_s^2+2\sum_{h=1}^{328}d_h^2=-53^2=-2809.
$$

At scale $10^{26}$, applying the 1,517 signed rows to the 4,569 meaningful coordinates gives the following exact integers.

| Quantity | Integer |
|---|---:|
| Signed right sides | −166404148376316561963975928283 |
| Residual box minimum | −114104894902444616198194649541 |
| Lower bound on the scaled objective | −280509043278761178162170577824 |
| Required scaled value | −280900000000000000000000000000 |
| Separation | 390956721238821837829422176 |

The tree has 8,192 coordinates, of which 4,342 have nonzero residual coefficients. The remaining padded coordinates contribute zero. The row decoder emits 133,966 terms, including zero coefficients. The input hash is `630f14a887d2aa5464d53614ba91c64413d64bd6f1b39f088bbdf35b9cba3a3b`.

## Sources and evaluation

* `CoeffTree.lean` and `SparseRows.lean` prove the signed, sparse coefficient update rule, the lower bound obtained by minimizing each coordinate at its two box endpoints, and exclusion of an exact objective.
* `Decode53.lean` defines every row, its signs, and its right side. `Certificate53Records.lean` contains the signed record stream. `ConcreteTables53.lean` selects the earlier five-coordinate table and 24 concrete scalar Gram tables.
* `Assignment53.lean` and `BlockValues53.lean` identify the actual finite set's indicator vector and evaluate the objective. `OrdinaryRows53.lean`, `OffsetValues53.lean`, `PairRows53.lean`, and `GramRows53.lean` supply the combinatorial equalities and inequalities for the decoded rows.
* `LedgerSemantics53.lean` checks domains, signs, and spectral centers and assembles the rows. `RightSide53.lean`, `PackedStates53.lean`, the generated transition modules, and `BoxMin53.lean` perform the numeric check. `FiniteCap52.lean` states the resulting finite-set theorem.

Regenerate the row stream with `python generate_records.py`. Run `python replay_records.py` to parse that exact Lean stream and independently reproduce the scalar bounds and 48 intermediate coefficient digests with Python integers. Its retained output is `typed-replay.json`. The proof of validity of the individual rows is also described in `../prefix-energy-refinement/Audit53.md`.

The native checker imports the existing H4 theorem, finite count modules from `../first-large`, and the spectral modules from `../spectral-replay`. The final axiom audit is obtained by compiling `FiniteCap52.lean` on the stock Lean toolchain after every dependency has produced its object file. The Python replay and the native axiom audit answer distinct verification questions.
