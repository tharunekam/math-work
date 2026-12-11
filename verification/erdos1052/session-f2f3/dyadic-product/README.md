# Conditional quadratic product bound from dyadic ranks

Session: `sess-20261211-2242-f2f3`.

This continues the verified rank-budget component at commit4cab1072. Original
mathematical argument: W154's DYADIC-SUBTREE-TAIL.md. The five original modules
and their completed verification under ../dyadic-rank remain unchanged.

## Exact new results

`Denominator.lean` proves `(X+1)^n < 2*X^n` whenever `2*n≤X`, including n=0.
The dyadic specialization gives `(2^L+1)^L < 2^(L*L+1)` for L≥2. The proof is
an exact induction after clearing denominators and uses no real analysis.

`Product.lean` works with a list of vertex/rank pairs, keeping their alignment
explicit. Individual inequalities `2^(2*L+h) < v*(2^L+1)` imply the scaled
product inequality. When at least L pairs occur, the surplus denominator
factors cancel using `2^L+1≤2^(2*L)`. No primality or distinctness is assumed.

`Quadratic.lean` combines these facts with the existing rank budgets. For L≥2,
L≤H, and the exact scaled mass `M=Σ2^(H-h)`, hypotheses

```
M < 2^H
2^H-2^(H-L) ≤ M
∀ (v,h) in rows, 2^(2*L+h) < v*(2^L+1)
```

imply

```
2^(L*L+triangle L-1) < product of all v.
```

The strict mass threshold replaces triangle L by triangle(L+1). The simpler
bound `2^(3*L*L/2) < product of all v` uses natural-number floor division. The
ambient adapter additionally requires that this actual product divides a
positive integer n. With L≥200000000000 it yields exactly

```
2^60000000000000000000000 < n.
```

This final huge exponent is obtained by symbolic power monotonicity, not by
trying to evaluate or store that integer. No evaluator threshold, axiom,
hypothesis, or checker setting is weakened.

## Verification and outstanding bridge

The compiler milestone records strict synchronous Lean4.33.1 compilation of all
three new sources with empty stdout/stderr and exit0. Full independent source,
type, axiom and fresh-process module kernel replay is recorded separately when
complete; the compiler receipt alone does not assert that later gate.

These are conditional numerical theorems. A separate formal supplier-forest
adapter still must establish the mass inequalities, the vertex bounds, the
large level and the actual product divisibility from a unitary-perfect integer.
The uniform exponent bounds, original problem, registered leaves, upstream
submission and leaderboard credit remain unclaimed by this packet. None of
those conditions is replaced by an axiom or an assumed root conclusion.

## Completed independent check

The complete eight-module packet at commit
`ec733b818e3462483f90ef95aed78bc220675728` passed eight strict fresh compiles,
eight native module kernel replays, 44 explicit type checks and standard-axiom
audits, and a kernel replay of the type-audit module. All compiler output and
all stderr streams are empty. The frozen full receipt is
`run-20261211-f2f3/receipt.json`, SHA256
`2781cab85fd0aeabd6f414a82752bd17f32f0f63f97521d1f1e92ad9254f62ba`.
Independent review SHA256 is
`706bd35650056166c990b2915e40ceb13ecd08b525020e166b77b187bb6776e5`.
The root separately checked every recorded command stream hash and exit code.
The original rank sources and all four original verification artifacts remain
byte-identical. Generated native objects are hashed but reproducible; only
source, verifier, plans, exact logs and receipts are tracked.
