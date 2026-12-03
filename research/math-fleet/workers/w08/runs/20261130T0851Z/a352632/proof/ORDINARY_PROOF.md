# A352632 finite H1: explicit arithmetic certificate

## Exact obligation and frozen source

The candidate proves exactly the admitted leaf **`oeis-a352632.R1.H1`**:

```lean
∀ n : ℕ, n ≤ 200 → 0 < n →
  ∃ a b c d : ℕ,
    0 < a ∧ (a + b) * (a + 2 * b) + c ^ 4 + 2 * d ^ 4 = n
```

The statement and reduction pin is main commit `2956822de1953b6d2153a08213e2e667b7176910`. `pinned_reduction.lean` preserves the exact admitted reduction blob `f8a26420753fc635e55fd4b6b9b8883dc77386f6`; `pinned_statement.lean` preserves parent statement blob `359d5706dfb5b075230ecbb55b8c667d3dfc5908`. The same prerequisite blobs are present at the unchanged pinned official-checker commit. The candidate uses only the H1 definition and never invokes the parent's unproved theorem.

Publish the exact `proof.lean` bytes as **`proofs/oeis-a352632.R1.H1.lean`**. They are 10,641 bytes, SHA-256 `c601888ba2ab0c390f4d023c885794ffaeda629ca6eeae4a1d26f046b5d0c258`, Git blob `93cbf7a9a8f14fc1a6b31c00e1259b0473c910de`.

The first import is `OMAReductions.R_oeis_a352632_R1`, and the sole declaration is `theorem OMA.solution : OMA.R_oeis_a352632_R1.H1`. The proof introduces n and the two assumptions, derives 1≤n by ordinary `omega`, then applies `interval_cases n`. Every resulting case has a literal four-tuple, with `norm_num` proving a>0 and the polynomial equality. The file contains exactly 200 explicit branches, for n=1 through n=200.

## Ordinary finite argument

For every integer n from 1 through 200, the complete `witnesses.json` table gives one quadruple (a,b,c,d). Each row satisfies a>0, b,c,d≥0, and the displayed polynomial identity. The generator checks all 200 rows with integer arithmetic, verifies there are no missing or repeated n, and writes the corresponding literal witnesses into the Lean source.

A complete search needs only:

- 1≤a≤14, because the product is at least a² and 15²>200.
- 0≤b≤9, because a≥1 makes the product at least (b+1)(2b+1); b≥10 would contribute at least 231.
- 0≤c,d≤3, because c⁴≤200 and 2d⁴≤200.

The generator examines this 2,240-element box and selects the first tuple for each n in lexicographic order. It found a tuple for every required input. Completeness of this search box explains the finite method, while correctness of the final certificate depends only on the explicit rows and their checked identities.

Both required endpoints are covered:

- n=1: (a,b,c,d)=(1,0,0,0), giving 1.
- n=200: (a,b,c,d)=(4,7,0,1), giving (4+7)(4+14)+0+2=11·18+2=200.

For n=0 the original premise 0<n is false. The proof retains that premise rather than changing the statement; n>200 is excluded by the other premise. Only a is required to be positive. The other variables remain natural numbers and may be zero, as the endpoint witnesses show.

The Python search is not trusted by Lean: the submitted file contains the resulting numerals and asks ordinary proof-producing tactics to certify every closed claim. No external program, native evaluator, or new axiom appears in the candidate.

## Artifacts and verification status

- `generate.py`: reproducible witness and source generator.
- `witnesses.json`: all 200 quadruples, SHA-256 `c0b26304e3664983672a2836ea0940f726b326297bb7a2651f77b698b831bdc9`.
- `GENERATION.json`: exact candidate identity, coverage and endpoint checks.
- `literal_guard.lean.txt`: the expanded expected type, independently stated for review.
- `SOURCE_IDENTITY.json`: exact proof, source, guard, generator and evidence hashes.
- `LINT.json` and `LINT_BINDING.json`: the original current static checker returned exit 0, `ok: true`, type `step`, polarity `proof`, exact target `OMA.R_oeis_a352632_R1.H1`, and no errors.

Static lint ran in an isolated temporary staging directory using exact matching prerequisite/data blobs and the unmodified checker; the current authenticated main comparison shows its bytes unchanged. The unrelated MathOverflow archive was omitted because this OEIS lookup does not consult it. The staging directory was removed after the check.

**Formal status: candidate awaiting hosted official checker.** No local Lean runtime was installed or invoked. Root handles the exact target lease, source commit, request commit, remote publication and authentic result audit. Independent witness/source review passed separately using the alternative coordinates u=a+b and v=a+2b. The reviewer reconstructed the entire Lean file from the ordered witness rows, checked all 200 identities and the literal guard, and found 96 different valid witnesses using a residual-factor enumeration. Its exact evidence is in `../a352632_review/REVIEW.md` and `../a352632_review/REVIEW.json`. The proof checkout identity, distinct from the admitted statement/reduction pin, is maintained by the controller in `../a352632_publication/PROOF_SOURCE_IDENTITY.json`.

A successful result solves only this registered H1 leaf. The unbounded H2 for n>200 and the parent conjecture remain outside this certificate.

