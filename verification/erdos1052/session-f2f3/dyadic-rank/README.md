# Exact dyadic tail counts and triangular rank budget

Session: `sess-20261211-2242-f2f3`.

This packet formalizes the missing numerical rank-budget component of the
existing W154 supplier-subtree argument. It proves conditional finite-list
results; it does not close Erdős1052 or a registered leaf.

## Statements

For natural `H,L` with `L≤H`, and any finite list `ranks`, define the exact
integer-scaled mass

```
M = (ranks.map (fun h => 2^(H-h))).sum.
```

Assuming `M < 2^H`, the weak threshold `2^H - 2^(H-L) ≤ M` gives

```
L ≤ ranks.length
L*(L+1) ≤ 2*ranks.sum.
```

The strict threshold `2^H - 2^(H-L) < M` gives

```
L+1 ≤ ranks.length
(L+1)*(L+2) ≤ 2*ranks.sum.
```

The source is slightly stronger than the physical application: it needs no
separate positivity, maximum-rank, distinctness, or ordering assumption.
Natural truncated exponents are handled by the proof. For physical dyadic
weights one can choose H at least the maximum rank, making the expression
exactly a common-denominator scaling. At L=H the strict assumptions contradict
each other; no boundary case is silently discarded.

The exported general tail-count statements additionally give, for every j≤L,
`L-j ≤ #{h>j}`, and the strict variant `L-j < #{h>j}`.

## Proof and source ancestry

- `Gap.lean` is a byte-identical copy of W154's original
  `research/math-fleet/workers/w154/valuation53/DyadicSubtreeCount.lean`.
  Its four elementary gap/count proofs remain credited to that original work.
- `Count.lean` splits ranks into coarse and fine lists. Powers-of-two
  divisibility and the original gap estimate give
  `2^(H-j) ≤ 2^(tailCount ranks j)*(2^H-M)`. Comparing exponents with the
  weak/strict mass deficit bounds proves the tail-count estimates.
- `Layers.lean` removes one unit from each positive rank. This splits the
  total rank into the first tail count plus the decremented sum. Induction
  accumulates the triangular budget; `twice_triangle` avoids natural division.
- `Order.lean` uses the standard verified merge sort and permutation lemmas.
- `Rank.lean` combines the actual compiled components and removes the
  ordering hypothesis internally.

Original mathematical source:
`research/math-fleet/workers/w154/valuation53/cyclotomic-suppliers/DYADIC-SUBTREE-TAIL.md`.
The earlier `DYADIC-SUBTREE-COUNT.md` uses a weaker threshold that can also be
handled by the strict theorem with L decremented.

## Verification and interpretation

All proof modules use only Init and the displayed local modules. The exact
runtime is the canonical project's Lean4.33.1 (commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6), pinned by FormalConjectures revision
9097e2f90e66d2f6244209cb1c07f7120d17ec53 and its Mathlib revision
0df444a360eaa60ab8c11dca51a86af692955474. No substitute Mathlib module is used.
The fresh verifier records strict compiler commands, source/object hashes,
stdout/stderr, exit codes, explicit theorem types, standard-axiom audits and
independent leanchecker invocations. Read the actual receipt for gate status.
These are local research-module receipts, not an official stock verdict.

## Remaining mathematical work

To apply the result to a free cyclotomic supplier component, a formal forest
adapter must establish the actual subtree ranks, the upper mass bound and the
weak/strict threshold from the original multiplicative identities. The
quadratic lower bound on the underlying integer also needs the corresponding
product estimate. These are separate obligations; no supplier theorem,
uniform exponent bound, registered proof, merge or leaderboard credit is
claimed here. Existing active H3, prefix, donor and cross-seed scopes remain
untouched.
