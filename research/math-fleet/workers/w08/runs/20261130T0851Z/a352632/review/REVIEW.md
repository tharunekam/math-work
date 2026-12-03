# Independent review: A352632 finite H1

**Verdict: PASS for exact-source, finite arithmetic and static proof review.** No local Lean run was performed, and hosted kernel/official-checker acceptance has not yet been observed.

## Exact artifact and source

| Item | Identity |
|---|---|
| Target | `oeis-a352632.R1.H1` |
| Proof path | `proofs/oeis-a352632.R1.H1.lean` |
| Proof-source commit S | `d98a7773040110c6919231dd0a0d5f8b86dfcd6a` |
| Proof SHA256 | `c601888ba2ab0c390f4d023c885794ffaeda629ca6eeae4a1d26f046b5d0c258` |
| Proof Git blob / bytes | `93cbf7a9a8f14fc1a6b31c00e1259b0473c910de` / 10,641 |
| Witness JSON SHA256 | `c0b26304e3664983672a2836ea0940f726b326297bb7a2651f77b698b831bdc9` |
| Statement/reduction source commit | `2956822de1953b6d2153a08213e2e667b7176910` |
| Reduction Git blob | `f8a26420753fc635e55fd4b6b9b8883dc77386f6` |
| Reduction SHA256 | `d146f4f5792307082ea609060aefdb70979dc3a2382ebe8840151a1436380012` |
| Parent statement Git blob | `359d5706dfb5b075230ecbb55b8c667d3dfc5908` |

The controller authenticated the immutable source-file readback at S and its one-file comparison, recorded separately in `a352632_publication/PROOF_SOURCE_IDENTITY.json`. This reviewer independently checked the local proof bytes, their SHA256 and Git blob, and the reduction/statement bytes against the admission records. No redundant remote retrieval was made. S is the proof-source commit; the statement/reduction source commit has a separate role.

The exact original H1 is:

```lean
∀ n : ℕ, n ≤ 200 →
  (0 < n →
  ∃ a b c d : ℕ, 0 < a ∧
    (a + b) * (a + 2 * b) + c ^ 4 + 2 * d ^ 4 = n)
```

Only a must be positive; b, c and d may be zero. All four coordinates and n are natural numbers. There are no floor divisions or implicit sign changes in this target.

## Witnesses, zero case and endpoints

The independently executed `verify_candidate.py` checks the exact frozen JSON, all 200 ordered n values, integral nonnegative coordinates, positivity of a, and every polynomial identity using exact integer arithmetic. All pass.

For n=0, the implication's premise `0 < n` is false, so no witness is required. For positive n, `1 ≤ n` and `n ≤ 200` give precisely the 200 cases used by the candidate. The endpoints are present:

- n=1 uses `(a,b,c,d)=(1,0,0,0)`.
- n=200 uses `(4,7,0,1)`, giving `(4+7)(4+14)+0+2 = 11·18+2 = 200`.

The author's finite box is complete. Since the polynomial is at least a², a≤14. Because a≥1, its product term is at least `(b+1)(2b+1)`; at b=10 that equals 231, so b≤9. Finally c⁴≤200 and 2d⁴≤200 imply c,d≤3.

## Independent enumeration

The second method does not enumerate the author's a,b box. It subtracts c⁴+2d⁴ from each n and factors the positive residual r as uv subject to

\[
1\le u\le v<2u.
\]

This condition is exactly equivalent to the original product parameterization: from a,b set u=a+b and v=a+2b; conversely set a=2u−v>0 and b=v−u≥0. These inequalities prevent any subtraction issue, and the two original factors become u and v.

For each n the checker tries c,d from 3 down to 0, and tests divisors u≤⌊√r⌋ using integer square root and exact division. The bound c,d≤3 is complete, and u≤v guarantees that testing divisors through √r is complete. This method independently finds a valid representation for every n=1,…,200. **96 of its witnesses differ from the author's witnesses.** Its complete output is saved in `INDEPENDENT_ENUMERATION.json`, SHA256 `94e6c23e010dee4410e801da2d92e39233c485755abd63b0c2bafe45c01a158d`.

## Formal source and guard

The whole candidate was reconstructed byte for byte from its inspected fixed prefix and exactly 200 ordered witness branches. It has the prescribed reduction import and one declaration:

```lean
theorem OMA.solution : OMA.R_oeis_a352632_R1.H1 := by
```

It introduces the original hypotheses, derives `1 ≤ n` with `omega`, applies `interval_cases n`, and closes every explicit witness with `norm_num`. The reconstructed file contains no additional declarations, axioms, placeholder proofs, commands or altered target. The expanded literal guard also matches the original H1 and refers to `_root_.OMA.solution`; its SHA256 is `8f66d8f5b2e5b70c10e4d6786b2f062953f93d6152dbbde659cdac9b0b9d2209`.

The author's recorded unmodified static lint identifies the exact H1 target and reports exit 0 with no errors. This is consistent with the source inspection; it is not a kernel result.

## Remaining acceptance gates

The actual hosted unmodified official checker must still accept these exact bytes, with the original root-qualified H1 guard, successful exits and a complete transitive axiom report restricted to `propext`, `Classical.choice` and `Quot.sound`. The imported parent statement remains unfinished, so its `sorryAx` must not occur in the proved theorem's actual dependencies.

Subsequent publication requires the owner protocol's exact-head PR check and confirmed merge. This review establishes the finite positive range only. It makes no claim about H2 or the unbounded parent conjecture, and no novelty claim.
