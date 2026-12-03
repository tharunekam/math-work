# A343411 finite H1: explicit arithmetic certificate

## Exact obligation and frozen proof

The candidate proves exactly the admitted leaf **`oeis-a343411.R1.H1`**:

```lean
∀ n : ℕ, n ≤ 200 → 1 < n →
  ∃ x y z w : ℕ,
    0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 3 + y ^ 3 / 2 + z ^ 3 / 3 + 2 ^ w = n
```

The statement and reduction source commit is `a2e84e16313577c6f3c368337a65aff55477d991`. The preserved reduction blob is `0976990df6febd83f3b25b0c43973fa130f4d99a`; the preserved statement blob is `bbed0f3197d9b8cf68c9a4783b53e9d622b488cc`. Fresh admission confirmed these exact prerequisite bytes also occur at the frozen official-checker commit. The proof uses the H1 definition and does not invoke the parent's unproved theorem.

The submission is **`proofs/oeis-a343411.R1.H1.lean`**, containing the sole declaration `theorem OMA.solution : OMA.R_oeis_a343411_R1.H1`. The frozen file has 10,614 bytes, SHA-256 `3d94ca4f2fe793fc459fd526a780c2788ee97a5af2f8c2c63c061da82bc01e6f`, and Git blob `62312e03117952479fe7d23923831a491ba3a50a`.

The controller's clean proof checkout is recorded separately in `../a343411_publication/PROOF_SOURCE_IDENTITY.json`. Its proof source commit is `8dff49d65f710fc5142ddf2c9920fb019134f5c9`, distinct from the statement/reduction pin and the later verifier request commit.

## Ordinary finite argument

For each natural n from 2 through 200, `witnesses.json` gives one explicit quadruple (x,y,z,w) with positive x,y,z and natural w. Its 199 rows satisfy the exact displayed identity. Every division is natural-number division, preserving the floor values in the original statement.

The finite search examines the complete box 1≤x≤5, 1≤y≤7, 1≤z≤8, and 0≤w≤7. Each summand is nonnegative and at most 200 in a possible representation. The first excluded coordinate values already contribute too much: 6³=216, 8³/2=256, 9³/3=243, and 2⁸=256. Thus this 2,240-tuple box contains every possible witness for the finite range. The standalone generator chooses the first valid tuple in lexicographic order for each required n, checks the integer identities, and writes the corresponding literal Lean branches.

Both endpoints are explicit:

- n=2 uses (x,y,z,w)=(1,1,1,0), giving 1+0+0+1=2.
- n=200 uses (x,y,z,w)=(1,3,8,4), giving 1+13+170+16=200. Here 27/2=13 and 512/3=170 are floor quotients, with remainders 1 and 2.

The cases n=0 and n=1 are vacuous because the original implication requires 1<n. The variable w remains an arbitrary natural number, including zero; 2⁰=1 is retained exactly.

In Lean, ordinary `omega` derives 2≤n, and `interval_cases n` creates exactly the 199 substantive cases. Each branch supplies its four numerals, and ordinary `norm_num` proves the three positivity conditions and the equality. The search program is not trusted by Lean: the submitted source contains the explicit certificate, with no external evaluator, `native_decide`, additional axiom, or `sorry`.

## Evidence and status

`generate.py` is a standalone standard-library generator. `witnesses.json`, `GENERATION.json`, the original pinned source copies, and `literal_guard.lean.txt` preserve the exact certificate, identities, and expanded expected type.

The unchanged current `tools/lint.py` returned exit 0, `ok: true`, exact target `OMA.R_oeis_a343411_R1.H1`, and no errors. `LINT.json` and `LINT_BINDING.json` record that result and every input Git blob. `run_static_lint.py` reproduces the check without Lean. Because the workspace had little free disk, the full unmodified catalog/data blobs were supplied through sealed anonymous memory files at their normal relative paths; the checker, proof, and prerequisites were ordinary staged files. Temporary staging and memory files were removed afterward. The unrelated MathOverflow archive was omitted because this OEIS lookup does not consult it.

Independent review checked all 199 identities, all three positivity conditions, each division by quotient and remainder, and the whole proof and literal guard. A separate reverse two-sum enumeration, with floor values obtained by counting multiples, covered every required n and produced 137 different valid witnesses. Its final evidence is in `../a343411_review/`.

**Formal status: static and independent arithmetic/source review passed; actual hosted official Lean acceptance remains pending.** No local Lean runtime was installed or invoked. The controller handles ownership, source/request commits, authentic hosted results, and publication. A successful check closes only H1; H2 for n>200 and the unbounded parent remain separate obligations.
