# Global extremizers have asymptotically uniform directional marginals

This ordinary statement uses global edge extremality, rather than single
star or full-direction optimality. It does not decide the limiting
density. It narrows the form a hypothetical limiting density above one
half would have to take, without changing the graphs or assuming a
degree-variance normalization.

Let `rho_n=ex(Q_n,C4)/(n 2^(n-1))` for `n>=1`. Averaging restriction to
facets proves this sequence is nonincreasing, so let `lambda=lim rho_n`.
For a square-free `H` in `Q_n`, let `p_i=e_i(H)/2^(n-1)` be the fraction
of retained direction-i edges. Its density is `rho(H)=(sum_i p_i)/n`.

## 1. A universal bound on exceptional directions

For every set `I` of `k>=1` coordinates, average over the fixed bits of
its complementary coordinates. The average density of the resulting
`Q_k` fibers equals `sum_(i in I) p_i/k`. Each individual fiber has
density at most `rho_k`. Thus

\[
\sum_{i\in I}p_i\le k\rho_k.
\tag{1}
\]

Fix `t>0` and choose `K` with `rho_K<lambda+t`. No square-free cube
graph in any dimension can have `K` directions with `p_i>=lambda+t`,
by applying (1) to those directions. Fewer than `K` exceptional
directions are allowed, independently of the dimension and of whether
the graph is extremal.

Now suppose `rho(H_n)->lambda`, including any sequence of global
maximizers. Then

\[
\frac1n\sum_i(p_i-\lambda)_+\le t+K/n.
\]

Let `n` tend to infinity and then `t` tend to zero. The signed mean
deviation tends to zero by assumption, so the average negative part
also tends to zero. Since `0<=p_i<=1`, this proves both

\[
\frac1n\sum_i|p_i-\lambda|\to0,
\qquad \frac1n\sum_i(p_i-\lambda)^2\to0.
\tag{2}
\]

This controls variation *among direction means*. It does not control the
vertex variance of the degree function, and it is not a statement that
every direction converges uniformly on arbitrary maximizing sequences.

## 2. A subsequence with a uniform lower bound in every direction

For an exact global maximizer, deleting direction `i` leaves two
square-free `(n-1)`-facets with total edge count at most `2 ex(Q_(n-1),C4)`.
Therefore every direction satisfies

\[
p_i\ge n\rho_n-(n-1)\rho_{n-1}
 =\rho_n-(n-1)(\rho_{n-1}-\rho_n).
\tag{3}
\]

For each fixed `k`, the nonnegative sequence
`a_n^(k)=rho_(n-k)-rho_n` is summable for `n>k`: every one-step
decrement appears at most `k` times. Because the harmonic series
diverges, `liminf n a_n^(k)=0`. Choose `n_j` strictly increasing
with `n_j>j` and `n_j (rho_(n_j-j)-rho_(n_j))<1/j`; this is possible
by applying the preceding liminf for each `k=j`. By monotonicity, for
every fixed `k` this single diagonal subsequence satisfies

\[
n_j(\rho_{n_j-k}-\rho_{n_j})\to0.
\tag{4}
\]

Along this subsequence (3) yields

\[
\min_i p_i\ge\lambda-o(1).
\tag{5}
\]

No choice of representative among global edge maximizers was required,
so (2)-(5) hold simultaneously for any minimum-degree-energy maximizers
at those dimensions. If `lambda>1/2`, this produces genuine global
maximizers in which **every** coordinate has a fixed positive excess
over half, while for each fixed `t` only boundedly many coordinates
exceed `lambda+t`. In particular, explanations relying on a positive
fraction of deficient directions cannot cover such a family.

## 3. Complementary facets are optimal to sublinear error per vertex

Fix `k`, and choose `k` directions `I` to *fix*, rather than retain.
For `z in {0,1}^I`, write `H_z` for the complementary `(n-k)`-facet.
Its nonnegative deficit is `Delta_z=ex(Q_(n-k),C4)-e(H_z)`. Exact
edge counting gives

\[
\frac{1}{2^k}\sum_z\frac{\Delta_z}{2^{n-k}}
 =\frac12\left[(n-k)\rho_{n-k}-n\rho_n+
                         \sum_{i\in I}p_i\right].
\tag{6}
\]

Along (4), take any sets `I` of fixed size `k` with
`sum_(i in I) p_i=k lambda+o(1)`. Equation (2) ensures uniformly sampled
`k`-sets have this property in probability. Equations (4) and (6) imply
the left side tends to zero. Since `k` is fixed and every deficit is
nonnegative, **each** of the `2^k` facets has

\[
\Delta_z=o(2^{n-k}).
\tag{7}
\]

This is stronger than edge-density near extremality, which would permit
`o((n-k)2^(n-k))` missing edges. In particular, after discarding the
constraints from finitely many typical directions, no complementary
facet permits an augmentation of order its number of vertices. The
statement is about edge count, not minimum energy inside the facet:
minimum energy of the original global graph does not imply an energy
tie-breaker for each independent facet.

Finally, (1) and (5) imply that for any growing `k=k(n)<=n` along
the same subsequence, *every* k-direction set I has average marginal
between `lambda-o(1)` and `rho_k=lambda+o(1)`. Hence its k-dimensional
fibers have mean density near `lambda`, uniformly in I. Their individual
deficits from `rho_k` are nonnegative, so a uniformly sampled fiber has
density near `lambda` in probability, also uniformly in I. This last
statement is density-scale only; it does not extend (7) to growing
codimension without a further rate argument.

The missing global step remains: none of (1)-(7) bounds total forced
directional pressure or proves `lambda=1/2`. Their use is to remove
directional marginal heterogeneity from a contradiction argument and
to make per-vertex facet augmentation a valid obstruction on typical
restrictions.
