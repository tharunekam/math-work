# Erdős 386: the remaining existence statement is open

## Decision

Do not treat `Erdos386.erdos_386.variants.forall.R1.H2` as a routine continuation of the reconstruction lemma. It is the unbounded existence assertion itself. In particular, it would establish infinitely many examples for `k = 2`, where the published problem catalogue reports an open question. Its universal quantifier over `k` is stronger than the original question.

The exact compiler dependency also explicitly labels the original, universal and `k=2` declarations `category research open, question`; their bodies are placeholders. They must not be invoked as proved lemmas. No proof or counterexample to the existence assertion was found in this bounded review.

The scheduled w01 worker has already authored the reconstruction H1 and is checking its exact source. This report does not duplicate that work and makes no runtime-verification claim about it.

## Immutable sources

- Selected repository main: `8f25765fb90e6a449159638d3082a1cd62b03583`.
- [Universal reduction](https://github.com/tharunekam/open-math-agents/blob/8f25765fb90e6a449159638d3082a1cd62b03583/reductions/Erdos386.erdos_386.variants.forall.R1.lean), Git blob `f2d927ee05b287659bb3b02ce45a606f44dba3e2`.
- [Two-case reduction](https://github.com/tharunekam/open-math-agents/blob/8f25765fb90e6a449159638d3082a1cd62b03583/reductions/Erdos386.erdos_386.variants.two.R1.lean), Git blob `4773d3812368aab9b5eac6239c8867257a7560bb`.
- Explicit public mathematical dependency: [FormalConjectures/ErdosProblems/386.lean](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/386.lean), commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Git blob `b00df12f10dc5f290354d25612855e28c229a355`.
- [Erdős Problems #386](https://www.erdosproblems.com/386), the mathematical problem catalogue cited by the pinned declaration. The retrieved listing labels it OPEN and supplies the examples below. A direct page fetch was restricted; the retrieved listing is not an exhaustive current-literature survey.

All three immutable Lean sources are preserved under `sources/` in this directory.

## What each statement actually asks

Write `P(n,k)` for the conjunction `2 ≤ k ≤ n-2` and equality of `n.choose k` with a product of consecutive primes.

| Declaration | Quantifier order at the pinned dependency |
|---|---|
| Original `Erdos386.erdos_386` | Infinitely many `n` admit some `k`; `k` may vary with `n`. |
| `variants.two` | Infinitely many `n` work for `k=2`. |
| `variants.forall` | For every fixed `k≥2`, infinitely many `n` work. |

Thus the universal variant implies the two-case variant, which implies the original question's positive answer. The reverse implications are not supplied.

The selected reduction's H2 is exactly:

```lean
def H2 : Prop :=
  ∀ k ≥ 2, ∀ N : ℕ, ∃ n ≥ max N (k + 2),
    Squarefree (n.choose k) ∧
    ∃ a b : ℕ, ∀ r : ℕ, r.Prime →
      (r ∣ n.choose k ↔ a ≤ r ∧ r ≤ b)
```

Its squarefreeness and gapless prime-support conditions are the number-theoretic content. The reconstruction H1 only changes how that content is expressed. It does not produce the witnesses for arbitrary thresholds.

The converse reformulation is also mathematically elementary: a product of distinct consecutive primes is squarefree, and its prime divisors form the corresponding prime-value interval. Consequently H2 should be viewed as the same positive universal existence problem, not a weaker analytic input that follows from the catalogue declaration.

## Why even the first case is substantial

For `k=2`, put `P = n(n-1)/2`. Then

`8P + 1 = (2n - 1)^2`.

Conversely, if `P≥6` and `8P+1` is a square, its positive square root is odd and gives an integer `n≥4` with `n.choose 2=P`. This is exactly the structure used by the selected two-case reduction: its remaining H2 asks for arbitrarily large products of consecutive primes with square discriminant.

The following examples listed by the catalogue satisfy that condition:

| n | n choose 2 | Consecutive-prime product |
|---:|---:|---|
| 4 | 6 | 2·3 |
| 6 | 15 | 3·5 |
| 15 | 105 | 3·5·7 |
| 21 | 210 | 2·3·5·7 |
| 715 | 255255 | 3·5·7·11·13·17 |

These examples can be verified by exact arithmetic. They do not establish infinitude. Likewise a finite unsuccessful search above them would not refute infinitude.

A genuine refutation of the universal H2 would need one fixed `k≥2` and a proof that all sufficiently large `n` fail. A proof of H2 would need an unbounded construction for every `k`. Neither follows from the elementary prime-support reconstruction, known individual examples, or finite computation.

## Continuation boundary

Retain the checked reconstruction contribution at its exact scope. Defer H2 pending a new mathematical idea or a verified theorem establishing the required unbounded prime-product family. This review makes no claim that the universal assertion is true, false, or resolved; it identifies the open mathematical problem that further proof work would have to solve.
