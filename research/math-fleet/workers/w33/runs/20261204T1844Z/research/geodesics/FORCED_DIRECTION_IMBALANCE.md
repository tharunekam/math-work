# Vertex covariance form of the forced-direction pressure identity

This is a derived addendum to `FORCED_DIRECTION_PRESSURE.md` by the
Lean-environment researcher. That note already proves the decomposition
into cardinality-forced and optional sites, including the exact
optional-component penalty. The observation here is its equivalent
vertex-level identity and the resulting variance comparison. No new
matching decomposition or independent defect bound is claimed.

## The exact input

Let H be square-free in Q_n, N=2^n, and assume every whole direction is
maximum-cardinality and then minimum-degree-energy with other directions
fixed. For the direction-i site link, let F_i be the sites whose status
is forced in **every** cardinality optimum, before imposing the energy
tie-breaker. Write sigma_i=+1 on retained sites and -1 on missing sites,
and w_i for the two outside degrees plus one. For an optional connected
component C, write W0,W1 for its two parity-side weights and W_S for its
currently retained weight. The referenced note proves the exact identity

\[
4D=\sum_i\sum_{t\in F_i}\sigma_i(t)(w_i(t)-n)-P,
\qquad
P=\sum_{i,C}\bigl(|W_0-W_1|+2(\min(W_0,W_1)-W_S)\bigr)\ge0.
\]

Each optional component has equally many selected and omitted sites.
Consequently the sum of sigma_i on all optional sites is zero.

## Exact vertex translation

At a cube vertex v define

\[
h_v=2d(v)-n,\qquad
s_i(v)=\begin{cases}
\sigma_i(v)&\text{if its incident i-site is forced},\\
0&\text{otherwise},
\end{cases}
\qquad
g_v=\sum_i s_i(v),\quad k_v=\sum_i|s_i(v)|.
\]

Thus g is the signed imbalance of forced incident directions and k is
their number. Expectations below are uniform over cube vertices. Since
optional signs sum to zero in each direction, lifting sites to their
two endpoints gives `E g=E h`.

For an i-site t with endpoints v,u, its weight satisfies

\[
w_i(t)-n=(h_v+h_u)/2-\sigma_i(t).
\]

The first term in the forced-pressure sum therefore contributes
`(1/2) sum_v h_v g_v`; the second contributes `-(1/2) sum_v k_v`.
Using `8D=sum_v h_v^2-Nn` gives the exact identity

\[
\boxed{\quad
\mathbb E[h(h-g)]+2P/N=n-\mathbb E k.
\quad}
\]

Because h and g have the same mean, this is equivalently

\[
\boxed{\quad
\operatorname{Var}(h)=n-\mathbb E k-2P/N+\operatorname{Cov}(h,g).
\quad}
\]

Discarding the nonnegative P and applying Cauchy yields

\[
\operatorname{sd}(h)\le\operatorname{sd}(g)+\sqrt{n-\mathbb E k}.
\]

Indeed, for x=sd(h), y=sd(g), `x^2<=xy+r` and `r>=0` imply
`x<=y+sqrt(r)`.

Thus `Var(g)=o(n^2)` would imply `Var(h)=o(n^2)` for a sequence of
such graphs. This localizes the possible degree variance to the forced
imbalance field. It does not control the mean degree surplus: `E g=E h`
removes the mean from the covariance identity. If every site is forced,
then g=h, k=n and P=0, and the identity is tautological. In particular
it does not exclude a hypothetical dense regular graph or supply the
unrestricted Erdős 86 conclusion.

## Small scope illustration

On `q4-joint-normal-positive-Q0.json`, the existing independent
`check_forced_direction_pressure.py` reports that direction zero has
six forced and two optional sites. Its forced pressure is 2 and its
optional pressure is zero. Therefore Q0=2 does not require that every
site of the direction be forced. This is consistent with the exact
pressure theorem: the positive contribution still comes from forced
sites. The full graph has D=-3, so it gives no positive total defect.
