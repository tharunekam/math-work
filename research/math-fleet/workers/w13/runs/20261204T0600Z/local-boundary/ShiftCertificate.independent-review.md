# Independent review: exact shift and divisor certificates

Reviewer: `prize_scout`; producer/compiler: `local_toolchain`.

## Reviewed bytes and verification scope

| Artifact | SHA-256 | Status |
|---|---|---|
| `../lean/ShiftCertificate.lean` | `c16eb39a557a766bc727a6d4b1a6c0d1410f20c67bd53261a65965ccd2765478` | Source review passed; matching strict Lean receipt exits 0 |
| `../lean/ShiftCertificate.receipt.json` | `89128b0a64cd6bfbb78321a95fe1e119e3354411d600f3d04fc79dff68bca14a` | Receipt reviewed; source hash matches |
| `../lean/CanonicalShiftCertificate.lean` | `f65bce8dd8903de79928156f3a19e4848eb235f624ffd096445f08f880e4100c` | Source review passed; matching hosted strict Lean receipt exits 0 |
| `../hosted/canonical-helper-check.json` | `c7a59ddd526e01b204042ea2cd29636f6b0040cebdb7b1ce438ddbd2d5fa8e83` | Exact source and all nine allowed axiom closures independently checked |

The pinned canonical statement is `FormalConjectures/ErdosProblems/647.lean` at Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Its complete question is existence of `n > 24` such that `⨆ m : Fin n, m + σ 0 m ≤ n + 2`. The reviewed helpers preserve the natural-number domain, strict predecessor range, standard divisor count, and bound.

## Quantifiers and boundary cases

The adapter maps a predecessor `m : Fin n` to `k = n - m` and maps a positive shift `k ≤ n` back to `n - k : Fin n`. Positivity and the upper bound on `k` are used before natural subtraction is rearranged. Thus no argument relies on an integer identity that fails for truncated natural subtraction.

The endpoint `k = n` is intentionally retained: it corresponds to `m = 0`. Mathlib's `σ 0 0 = 0`, so it imposes the same harmless zero term as the canonical supremum. For `n = 0`, `Fin 0` has no elements and there are no positive shifts with `k ≤ 0`; the equivalence is valid. The finite-range boundedness argument in `ciSup_le_iff'` is available also for the empty range, and the right bound is nonnegative.

Negating the adapter yields precisely one positive shifted witness with `k + 2 < σ 0 (n-k)`. It does not change a universal question into a finite-prefix assertion.

## Divisor pairing and lower bounds

The disjoint-pairing theorem explicitly requires `m ≠ 0`, divisibility of every listed element, and disjointness of the finite set from its image under `d ↦ m/d`. Divisibility together with `m ≠ 0` prevents zero from being an element. The complement map is injective on divisors of nonzero `m`; the proof invokes the Mathlib theorem with both divisibility hypotheses. Each image element is itself a divisor, and the union cardinality uses explicit disjointness. Thus `2 * card s` is justified without double counting.

The square-bound specialization uses the strict inequality `B^2 < m`. Every listed divisor is at most `B`, while every listed complement is strictly larger than `B`. The square-root midpoint cannot be counted twice. `B^2 < m` also provides the required nonzero argument. Rewriting `m.divisors.card` through `ArithmeticFunction.sigma_zero_apply` preserves the exact canonical divisor-count function.

The modular helper requires both `d ∣ q` and `r ≡ k [MOD d]` in addition to `n ≡ r [MOD q]`. It concludes only the supported divisibility `d ∣ n-k`. Its standalone statement also remains true when `n < k`, because the difference is zero; the rejection theorem separately requires `k ≤ n` and a positive square cutoff. No modular class coverage is assumed or manufactured.

## Canonical type guard

The guard adds

```lean
theorem canonical_target_iff :
    (type_of% @Erdos647.erdos_647) ↔ (∃ n > 24, Good n) := Iff.rfl
```

Lean 4.33.1 implements `type_of%` in `Lean/Elab/BuiltinTerm.lean` by inferring the elaborated term's type. The statement therefore extracts the canonical theorem's proposition, rather than using its placeholder proof as a premise. `Iff.rfl` is the appropriate exact definitional guard. The following shift guard rewrites only this equivalence and the proved adapter. The matching hosted receipt verifies both guards on these exact bytes with allowed axiom closures.

The hosted replay is [run 47282635380](https://github.com/tharunekam/math-work/actions/runs/47282635380), job `144871681556`, at research source commit `4b0e4659ec0fd63460058f4edc40b15da64de3e4`. The helper command exited zero in 3.120811 seconds with empty stderr. I independently recomputed all 16 entries in its extracted `SHA256SUMS` manifest, checked the helper hash against the current source, and checked the canonical statement's hash against the pinned local source. All matched. `CanonicalShiftCertificate.independent-review.json` records these checks. The two guards and seven helpers each print only `propext`, `Classical.choice`, and `Quot.sound`.

## Axiom and acceptance boundary

The matching `ShiftCertificate` receipt used `lean-direct -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false`, Lean 4.33.1, and the recorded pinned Formal Conjectures/Mathlib commits. It reports exit code zero and all seven public theorem axiom closures contain only `propext`, `Classical.choice`, and `Quot.sound`. The source adds no axiom, `sorry`, `admit`, unchecked native computation, external result assertion, or assumption of residue coverage.

**Review conclusion:** the internal helper suite and its exact canonical type bridge pass independent source and receipt review. Neither the helpers nor the canonical type guard establish or refute the full existence question. No full-root checker acceptance or upstream submission readiness follows from this review.
