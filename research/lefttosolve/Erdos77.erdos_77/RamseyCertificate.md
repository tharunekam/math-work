# Numerical finite Ramsey certificates

`RamseyCertificate.lean` turns the necessary condition in
`Erdos77Finite.coupled_ramsey_binomial_bound` into an upper-bound certificate
for the exact pinned definition of `SimpleGraph.diagonalRamsey`.

Suppose `2 ≤ s ≤ k` and proved natural-number bounds satisfy

\[
R(s,k)-1\le A,\qquad R(k-s,k)-1\le B.
\]

The certificate theorem proves `R(k) ≤ N` whenever the explicit inequality

\[
2^{q-1}\left(2AN^q+\binom Ns B^q\right)
  <N(N-1)^q
\]

holds. Here every exponent and subtraction is over natural numbers, as in
the source theorem. If `N < R(k)`, exact Ramsey minimality supplies an
avoiding graph on `Fin N`. The proved coupled moment inequality applied to
that graph gives the reverse weak inequality. Monotonicity substitutes the
proved bounds `A` and `B`, giving a contradiction.

## Concrete certificate

The file proves `R(2,k) ≤ k` directly: an edge-free graph is empty, so its
complement contains all `k` vertices as a clique. It proves `R(1,k) ≤ 1`
using the singleton clique.

For `s=2`, `k=3`, `q=1`, `N=6`, `A=2`, and `B=0`, the certificate becomes

\[
2^0\left(2\cdot2\cdot6+\binom62\cdot0\right)
  =24<30=6(6-1).
\]

Thus `Erdos77Certificate.diagonalRamsey_three_le_six` proves `R(3) ≤ 6`
through the coupled inequality. This recovers a classical finite bound;
it does not settle the existence or value of the asymptotic Ramsey growth
limit in Erdős problem 77.

## Dependency and verification

The sole import is a private `Support.olean` rebuilt from the frozen
`Support.lean` source with SHA256
`69eb6126db0a175f54b4f768bd8c413cd1119aaa4bff7de024d2cd0a5d53c1f6`.
`RamseyCertificate.receipt.json` records that dependency's exact source and
olean hashes, build command, and complete build output, as well as the
certificate's separate direct Lean command and output. The canonical
source and its `Checkpoint1` copy are identical after a successful check.
