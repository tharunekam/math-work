# All-level coprime-cofactor verification

The original target is `lemmas/CoprimeCofactorObstructions.lean` at SHA-256 `a7881e122dc3b92294914e9c6e16e9ae591df632d930db1160f0c3ebe74be8ac`. The stock job for the original coprime and binary files is [Actions run 47995882137](https://github.com/tharunekam/math-work/actions/runs/47995882137). The pinned Lean release is 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Mathlib is `0df444a360eaa60ab8c11dca51a86af692955474`, and Formal Conjectures is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

## Checked arithmetic and exact dependency type

`Uniform53.exists_seed_progression_of_dirichlet` strictly compiled in 3.245 seconds. It gives arbitrarily large odd cofactors `d` coprime to an arbitrary positive `M`, and a prime `q = 2^(k+1)*d + 1` satisfying `q % 53 = 2` and `9 ∣ q+1`, for every dyadic level `k`. Its only added input is the standard Dirichlet theorem for a natural-number arithmetic progression. The source supplies the original literal prime 53 by the separately compiled `W154Prime53` theorem. It proves positivity of the auxiliary product using coprimality with 2, and membership of 53 in the auxiliary filter using the two decidable inequalities. These changes use the same parameters and conclusions as the original Chinese remainder argument.

The native checker reads the actual public and private serialized kernel types of Mathlib's `Nat.forall_exists_prime_gt_and_modEq` and the actual private proof object of the cofactor helper. It requires both private constants to be genuine `thmInfo` values. Lean's `Expr.equal` confirms that the public and private Mathlib declarations have identical types. Lean's `Expr.eqv` confirms that this complete kernel type is alpha-equivalent to the first binder of the helper. `Expr.equal` between the argument binder and Mathlib's type is false, consistent with their different binder names. The comparison constructs no environment or declarations. `dirichlet-type-match.json` records all six object hashes, the exact command and exit 0.

The arithmetic compiler receipt is `CofactorProgressionArithmetic.receipt.json`. Its separate kernel replay was externally killed without a Lean diagnostic; that attempt is recorded in `arithmetic-kernel-attempt.json`.

## Reproduce the object comparison

Build the two supplied `.lean` modules with a checkout using the pinned Lean and Mathlib, then compile the checker with the matching Lean headers and shared-library directory. Supply actual `.olean` paths for the Mathlib theorem and the local result. Keep `.olean.server` and `.olean.private` alongside each `.olean`.

```sh
cc -O2 -I"$LEAN_RELEASE/include" ComparePinnedTypes.c \
  -L"$LEAN_RELEASE/lib/lean" -Wl,-rpath-link,"$LEAN_RELEASE/lib/lean" \
  -lleanshared -o ComparePinnedTypes
LD_LIBRARY_PATH="$LEAN_RELEASE/lib/lean" ./ComparePinnedTypes \
  "$MATHLIB_ROOT/.lake/build/lib/lean/Mathlib/NumberTheory/LSeries/PrimesInAP.olean" \
  Nat.forall_exists_prime_gt_and_modEq \
  CofactorProgressionArithmetic.olean Uniform53.exists_seed_progression_of_dirichlet
```

## Remaining checks

The compiled helper can be specialized by applying `@Nat.forall_exists_prime_gt_and_modEq`. Local attempts to elaborate a direct alias with the full analysis dependency graph received external SIGKILLs without type errors. The pinned public interfaces, IR signatures and IR files were located for all 3,678 packages/modules in the union of the Dirichlet and quadratic-reciprocity input graphs. The direct alias alone used 3,673 of these. The real QR proof of `Level18Uniform.reciprocity_seed` likewise hit an external SIGKILL before a Lean diagnostic. `other-compiler-attempts.json` preserves the source hashes, commands, timing and statuses. The original coprime module and its five-name audit still await a successful complete run. The already checked W154 square-path theorem supplies the unitary-perfect-number input to that remaining proof.
