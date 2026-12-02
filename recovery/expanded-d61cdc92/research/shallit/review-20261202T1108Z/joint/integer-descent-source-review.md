# Independent source review of the integer descent audit

## Verdict and exact version

**Source-fidelity pass.** The four generic integer identities and the local two-row implication in `DescentAuditInt.lean` faithfully express the corresponding algebra in the reviewed joint-classification proof. The if-based maps introduce no coordinate discrepancy, and the pointwise zero hypotheses are sufficient for the stated function equality.

Reviewed source:

- Path: `/workspace/scratch/7200d40d1004/shallit-complementary-review/algebra/DescentAuditInt.lean`
- SHA256: `7643bb15041fac5c08f976057ff414a8fc825727f362072dadb81c19109568d5`
- Comparison source: the joint-classification note at SHA256 `2eb920bf04518fc59aeee72261dfbc8077b8cfc1d4ad15004d2f723bf95f1170`.

I did not compile the file or rerun a checker. After completing the source review, I read the supplied root-owned compilation receipt and log; their result and exact hashes are recorded in section 4. The earlier rational source review is unchanged.

## 1. Exact integer domain and coordinate maps

The type is

```lean
abbrev Profile := Fin 4 → Int
```

The sequences `u` and `v` are arbitrary functions from `Nat` to this profile type. Thus all profile entries and differences are integers; subtraction is integer subtraction, not truncated natural subtraction. Time is natural and only the current and next time are used.

Evaluating the if-based definitions gives the complete coordinate table:

| Lean coordinate | `evenMap x` | `oddMap x` | Letter coordinate in the note |
|---:|---|---|---:|
| 0 | \(x(0)+x(2)\) | \(0\) | 1 |
| 1 | \(x(1)\) | \(x(0)+x(3)\) | 2 |
| 2 | \(x(3)\) | \(x(1)\) | 3 |
| 3 | \(0\) | \(x(2)\) | 4 |

There are no other coordinates in `Fin 4`, so the final `else` branches have exactly the required fourth-coordinate meaning. These maps are the integer forms of the substitution maps \(E\) and \(O\). The definitions of `yEven` and `yOdd` are exactly

\[
Y_0(t)=EU(t)+OV(t),\qquad Y_1(t)=OU(t)+EV(t+1).
\]

Writing them pointwise avoids relying on a profile-addition notation; it does not change the mathematical statement.

## 2. The five statements

With one-based subscripts for comparison with the research note, the declarations state:

\[
\begin{aligned}
U_1(t)&=Y_{0,1}(t)-Y_{1,4}(t),\\
U_3(t)&=Y_{1,4}(t),\\
U_2(t+1)-U_2(t)
&=Y_{0,2}(t+1)+Y_{0,4}(t+1)-Y_{1,1}(t)-Y_{1,3}(t),\\
U_4(t+1)-U_4(t)
&=Y_{0,1}(t)+Y_{0,3}(t+1)-Y_{1,2}(t)-Y_{1,4}(t).
\end{aligned}
\]

All signs, shifted times, and coordinate indices match the previously reviewed identities. After expansion, these are identities of integer linear expressions, so the use of `simp` followed by `omega` is mathematically appropriate. This mathematical source check is separate from the supplied compilation result recorded below.

The fifth declaration, `two_parent_rows`, assumes

\[
\forall i,\quad
Y_0(t)_i=Y_1(t)_i=Y_0(t+1)_i=Y_1(t+1)_i=0,
\]

with each of the four zero conditions supplied as its own pointwise hypothesis. It concludes \(U(t+1)=U(t)\) as functions on `Fin 4`.

These hypotheses are precisely vector vanishing at two consecutive parent rows, expressed without a vector-zero instance. For coordinates 0 and 2, the proof uses the corresponding identities at both times. For coordinates 1 and 3, it uses a difference identity at the initial time. The explicit four-way case split covers all elements of `Fin 4`; `funext` turns the resulting pointwise equality into profile equality.

The theorem includes \(t=0\) without any boundary exception: no predecessor or negative time is used. It does not itself derive which parent indices are available from an original window.

## 3. Precise formal scope

The five displayed statements concern **integer-valued profiles and natural time**. The supplied successful compilation receipt supports their local acceptance at the exact source hash above. This file does not establish a theorem over rational-valued profiles or define a coercion/scaling transfer from rational profiles.

The opening comment that a finite rational kernel can be scaled to integer coefficients is mathematically correct: a common nonzero denominator for its finitely many coefficients provides such a scaling. However, the source does not define a rational kernel vector, its common denominator, integer coefficient polynomials, or the resulting profile sequences. Accordingly, that bridge remains an informal mathematical observation and must not be listed as an additional formal theorem.

In particular, this integer file contains no formal proof of any of the following:

- The indicator sequence or its substitution identities.
- Identification of the generic sequences with polynomial actions on that indicator sequence.
- Original-to-parent window bounds, including the separate B-window treatment at zero origin.
- The induction, overlap-free input, common-period argument, recurrence propagation, or alternating-term removal.
- Any finite rank certificate, the Mahler independence proposition, the complete joint theorem, or scalar Hankel nonsingularity.

The source has no `sorry`, admitted result, or custom axiom declaration. Its five `#print axioms` commands request the actual dependencies of the five theorems; the supplied output is recorded next.

## 4. Supplied compilation receipt and log

I read the root-owned `DescentAuditInt-receipt.json` and `DescentAuditInt.log` without rerunning compilation. Their hashes are:

| Artifact | SHA256 |
|---|---|
| `DescentAuditInt-receipt.json` | `aac614fdd7de3968c087a4ad5f8341742f94f02633076e55d36944918939acb7` |
| `DescentAuditInt.log` | `b291a339d7e9b4a478333742d403e96222cce2ffb10d0abead02ad5c2b58e626` |

The receipt identifies the exact source hash reviewed above, reports Lean 4.33.1 at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, exit code 0, and no timeout. The log's actual hash agrees with the hash stored in the receipt. Its five axiom reports are:

| Declaration | Reported axioms |
|---|---|
| `first_coordinate_identity` | `propext` |
| `third_coordinate_identity` | `propext` |
| `second_difference_identity` | `propext`, `Quot.sound` |
| `fourth_difference_identity` | `propext`, `Quot.sound` |
| `two_parent_rows` | `propext`, `Quot.sound` |

The receipt explicitly marks the full conjecture and official checking as false. This source audit and the consistent supplied receipt support the narrow statement that the five integer algebra declarations passed the reported local Lean run. I did not independently reproduce the runtime or sandbox configuration.

## Conclusion

No source-fidelity correction is needed. The file accurately isolates a small integer algebra component of the joint proof, and the supplied local compilation passed for the reviewed hash. The rational scaling bridge and the full theorem remain outside its formal scope.
