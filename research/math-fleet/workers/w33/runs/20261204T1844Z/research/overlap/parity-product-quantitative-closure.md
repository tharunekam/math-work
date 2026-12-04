# Quantitative closure of the parity-layer product class

This note concerns only the product construction defined in
`parity-product-defect.md`. It does not reduce arbitrary cube subgraphs to
that construction and does not settle the unrestricted Erdős problem.

## Parameters for one product

For a graph `J ⊆ Q_s`, write

\[
q(J)=\frac{2e(J)}{2^s}-\frac s2,
\qquad
\delta(J)=\frac{D(J)}{2^s}.
\]

Its edge density is `1/2+q(J)/s`. Let `F` be the parity-layer product of a
vertical graph `K ⊆ Q_r` and disjoint horizontal graphs `A,B ⊆ Q_k`. If
`R` horizontal edges are uncolored and `x=R/2^k≥0`, the exact edge count and
the defect bound from the preceding note give

\[
q(F)=q(K)-x,
\tag{1}
\]

\[
\delta(F)\le\delta(K)
   +x\left(\frac{k-1}{2}-q(K)\right).
\tag{2}
\]

Equation (1) is already the simplest density obstruction: a product step
never increases the surplus `q` above half the ambient degree.

## Arbitrarily many product steps from a fixed seed

Start with `K_0 ⊆ Q_(r_0)`. At step `i`, append `k_i≥1` coordinates using
arbitrary disjoint square-free horizontal graphs, with normalized uncolored
count `x_i≥0`. Let `K_i` be the result, let `q_i=q(K_i)`, and let
`n=r_0+Σ_i k_i` be the final dimension. Suppose the final density is at
least one half, so `q_t≥0`.

By (1),

\[
q_0\ge q_1\ge\cdots\ge q_t\ge0,
\qquad \sum_i x_i=q_0-q_t\le q_0.
\]

In particular,

\[
\rho(K_t)-\frac12=\frac{q_t}{n}\le\frac{q_0}{n}.
\tag{3}
\]

For a fixed seed this is an `O(1/n)` density surplus, independently of the
number and dimensions of the product steps. Thus this whole iterated class
cannot supply a positive limiting-density counterexample to Erdős 86.

Summing (2) also yields the quantitative defect estimate

\[
\begin{aligned}
\delta(K_t)
 &\le \delta(K_0)+\frac12\sum_i(k_i-1)x_i-\sum_i q_{i-1}x_i\\
 &\le \delta(K_0)+\frac n2 q_0.
\end{aligned}
\tag{4}
\]

Therefore fixed-seed products have `D(K_t)=O(2^n n)` whenever their density
is at least one half. This is the scale sufficient for a spectral defect
argument, but (3) is the stronger and simpler way to establish the density
claim in this restricted class.

For an exact accounting of the discarded negative term,

\[
\sum_iq_{i-1}x_i
 =\frac12\left(q_0^2-q_t^2+\sum_i x_i^2\right),
\]

which follows by telescoping `q_i=q_(i−1)−x_i`.

## Varying seeds

The same argument applies to varying seeds whenever `q_0=o(n)` and
`δ(K_0)=o(n²)`: (3) gives density surplus `o(1)`, and (4) gives normalized
defect `δ(K_t)=o(n²)`. For example, the standard degree identity

\[
q(K_0)^2+\operatorname{Var}(d_{K_0})
 =\frac{r_0}{4}+2\delta(K_0)
\]

shows that `δ(K_0)≤C r_0` implies
`q_0≤sqrt((1/4+2C)r_0)` when `q_0≥0`. The final density surplus is then
`O(n^(−1/2))` since `r_0≤n`, and (4) gives `δ(K_t)=O(n^(3/2))`.

## What remains open in this route

There is no claim that an arbitrary global edge extremizer, or an arbitrary
star minimum-variance normal form, has a parity-layer product description.
The unresolved requirement remains a subquadratic defect bound for such
unrestricted normal forms. The product calculation rules out one attempted
source of counterexamples and records the exact reason it cannot work.
No Lean certification of this note is claimed.
