# Independent review: A343411 finite H1

**Verdict: PASS for exact-source, finite arithmetic and static proof review.** No Lean run was performed by this reviewer, and no hosted kernel acceptance is claimed.

## Exact identity and statement

| Item | Identity |
|---|---|
| Exact target | `oeis-a343411.R1.H1` |
| Proof path | `proofs/oeis-a343411.R1.H1.lean` |
| Proof-source commit S | `8dff49d65f710fc5142ddf2c9920fb019134f5c9` |
| Proof SHA256 | `3d94ca4f2fe793fc459fd526a780c2788ee97a5af2f8c2c63c061da82bc01e6f` |
| Proof Git blob / bytes | `62312e03117952479fe7d23923831a491ba3a50a` / 10,614 |
| Witness JSON SHA256 | `51f717a67130ef08d9646a48aa1be18a4c2189abaa45c4710dd22861d8025d6a` |
| Statement/reduction commit | `a2e84e16313577c6f3c368337a65aff55477d991` |
| Reduction Git blob | `0976990df6febd83f3b25b0c43973fa130f4d99a` |
| Reduction SHA256 | `5916be5d35cb2ca2ef2b8d6a1c2cfab30c12ccc4710e8334d9ff91a5dfd1b830` |
| Parent statement Git blob | `bbed0f3197d9b8cf68c9a4783b53e9d622b488cc` |

The controller authenticated S, its exact proof-file readback and its one-file addition. Those facts are recorded in the separate `a343411_publication/PROOF_SOURCE_IDENTITY.json`. This reviewer independently checked the local proof bytes, their SHA256 and Git blob, and the source reduction/statement bytes against the authenticated admission records. The proof-source commit and statement-source commit remain distinct.

The literal original H1 is:

```lean
∀ n : ℕ, n ≤ 200 →
  (1 < n →
  ∃ x y z w : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    x ^ 3 + y ^ 3 / 2 + z ^ 3 / 3 + 2 ^ w = n)
```

x, y and z must all be positive. The exponent w may be any natural number, including zero. Both divisions are natural-number division, hence floors of the corresponding nonnegative rational quotients.

## All required cases and endpoints

The independent checker verifies the frozen witness JSON, exactly 199 ordered values n=2,…,200, every natural coordinate, all three positivity conditions and every identity. For each witness it checks the two divisions by Euclidean quotient/remainder:

\[
y^3=2q_y+r_y,\quad 0\le r_y<2;\qquad
z^3=3q_z+r_z,\quad 0\le r_z<3.
\]

It computes powers of two by an integer bit shift and compares them with exponentiation. All checks pass.

n=0 and n=1 are vacuous because the original implication assumes `1 < n`. The source derives `2 ≤ n` from that original hypothesis; these two values are not omitted required witness cases.

- For n=2, `(x,y,z,w)=(1,1,1,0)` gives `1+0+0+1=2`. Positive y and z are compatible with their floor terms being zero. The allowed exponent w=0 contributes **1**.
- For n=200, `(1,3,8,4)` gives `1+13+170+16=200`. Here `27=2·13+1` and `512=3·170+2`; the identity uses the required floors.

The finite box is complete: x³≤200 implies x≤5; floor(y³/2)≤200 implies y³≤401 and y≤7; floor(z³/3)≤200 implies z³≤602 and z≤8; 2ʷ≤200 implies w≤7 because 2⁸=256.

## Distinct independent enumeration

The second enumeration uses a two-sum decomposition. It builds a lookup table for

\[
\left\lfloor y^3/2\right\rfloor+\left\lfloor z^3/3\right\rfloor
\]

and subtracts x³+2ʷ from each required n. It evaluates each floor by **counting positive multiples of its denominator up to the numerator**, independently of the author's `//` evaluation, and checks the resulting defining floor inequalities. It chooses coordinates in descending order rather than the author's lexicographic order.

This method covers all 199 required n values and produces **137 different witnesses**. The complete alternative table is `INDEPENDENT_ENUMERATION.json`, SHA256 `120293f78997ee5472df409b865042dac83f60576224babf4ff045dabff18b84`.

## Exact formal source and guard

The entire 10,614-byte proof was reconstructed from its inspected fixed prefix plus exactly 199 ordered witness branches. It imports `OMAReductions.R_oeis_a343411_R1` and declares exactly:

```lean
theorem OMA.solution : OMA.R_oeis_a343411_R1.H1 := by
```

It introduces the original hypotheses, derives `2 ≤ n` with `omega`, applies `interval_cases n`, and gives each explicit quadruple with `norm_num`. Whole-file equality rules out extra declarations, commands, axioms, placeholder proofs or target changes in these exact bytes.

The expanded literal guard matches the original quantifiers, positivity requirements, divisions and exponent, and refers to `_root_.OMA.solution`. Its SHA256 is `f4f00abddfab56b148df431ff723b2ab43d34cce503d6e2174761b5c5ea43349`. The author's recorded unmodified static lint identifies the same target and reports exit 0 with no errors; that record is not a kernel result.

## Remaining evidence and scope

The new request must bind the reviewed source S, proof hash/blob and exact target through the already reviewed generic adapter. No repeated adapter audit or runtime test is needed for an unchanged adapter.

Actual hosted acceptance must still verify these exact bytes, the original root-qualified H1 guard, zero lint/build/proof/checker exit codes and a complete transitive axiom report restricted to `propext`, `Classical.choice` and `Quot.sound`. The unfinished imported parent statement must not introduce `sorryAx` into the proved theorem's dependencies. Publication subsequently requires the owner's exact-head PR and merge evidence.

The result of this review covers the finite range 2 through 200 only. It does not prove H2 or the unbounded parent conjecture, and it makes no novelty claim.
