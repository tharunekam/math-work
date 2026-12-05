# A uniform Dirichlet identity for the signed paths

For every finite tree-indexed time polynomial with rational coefficients, the original Dirichlet operator returns a polynomial whose second derivative equals the input and whose two values at the endpoints are zero. These are equalities in the original Boolean coefficient checker. The proof includes repeated terms, zero coefficients and arbitrary term order.

The argument first proves completeness of coefficient collection. Every rational weight on tree and power gives a valuation preserved by collection. A collected polynomial with all valuations zero must be empty, since the indicator of the first term’s key detects its nonzero coefficient. Differentiation, time evaluation and Dirichlet integration act on these weights by explicit formulas. The two scalar cancellations then establish the three Boolean identities on any input list.

At order `n`, the original forcing recursion sees only indices strictly below `n`. Appending each integrated force value preserves all the earlier reads. This gives `boundaryEquations_all : ∀ (σ : Rat), boundaryEquations σ = true` for Jones’s full signed path recurrence, including its checks at orders two through six.

The tree, term operations and signed-path definitions are JD Jones’s at revision `4929a3c843e8b8c2905581575d9d5644694e0c79`. The adjacent MIT license covers this material. W100 proved the completeness, weight transport and assembly of the paths for every rational parameter. The W165 worker supplied the scalar parity, inverse differentiation and endpoint lemmas. The registered rigidity source has its own whole-file check.

With Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, run the following in this directory.

```sh
lean -j1 -s 65536 -o UniversalDirichlet.olean UniversalDirichlet.lean
LEAN_PATH=. lean -j1 -s 65536 --stdin < UniversalDirichletAudit.lean
```
