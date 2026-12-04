# An ordinary-scale obstruction stable under finite affine perturbations

The set $C=1+D^*\subset[1,2]$ of the companion mixed-radix construction
has zero modified Fourier dimension and zero Hausdorff
$h_\theta$-measure for every $0<\theta<1$. Translation by one preserves
the magnitudes of Fourier coefficients of measures and the Hausdorff
measures. The next argument shows that it simultaneously survives
nearby **multiplicative** perturbations in the very same coordinate.

**Proposition.** For each positive integer $k$ there is a neighborhood of
the identity affine map such that for any $k$ maps $g_1,\ldots,g_k$ in this
neighborhood, some $y\in C$ satisfies $g_j(y)\in C$ for every $j$. In
particular the same $C$ satisfies the stated Fourier and gauge bounds in
ordinary scale space while $C\cap t_1C\cap\cdots\cap t_kC$ is nonempty
for all $t_j$ sufficiently close to one.

**Proof.** Include $g_0=\mathrm{id}$ and denote the total number of maps
by $l=k+1$. Conjugate the maps by translation by one, so it suffices to
prove the conclusion for $D^*$ and affine maps $h_j$ near the identity.
Require all slopes to be in $[1/2,2]$. Choose $N$ so every subsequent
radix exceeds $100l$. Choose a depth-$N$ cylinder with an allowed
prefix, and take its closed middle quarter $J_N$. Its length is
$1/(4M_N)$. If the maps are close enough to the identity uniformly on
$[0,1]$, all $h_j(J_N)$ lie strictly inside this common cylinder.

Suppose a closed interval $J_n$ of length $1/(4M_n)$ with all constraints
through level $n$ satisfied has been chosen. To enforce the next digit
condition, remove from $J_n$, for each $j$, the inverse image of all
closed intervals of radius $1/M_{n+1}$ about the points of
$M_n^{-1}\mathbb Z$. Every remaining point has an allowed next digit
after $h_j$, since its fractional part after multiplication by $M_n$
lies strictly between $1/b_{n+1}$ and $1-1/b_{n+1}$.
The interval $h_j(J_n)$ has length at most $1/(2M_n)$.
Even after enlarging it at both ends by $1/M_{n+1}$, it can meet at most
two grid points. Thus there are at most $2l$ closed intervals to remove,
each of length at most $4/M_{n+1}$ since the slopes are at least $1/2$.
The total length removed is at most $8l/M_{n+1}$. At least one of
the at most $2l+1$ remaining components consequently has length at least

$$
\frac{b_{n+1}/4-8l}{(2l+1)M_{n+1}}>\frac1{4M_{n+1}}.
$$

Choose a closed interval $J_{n+1}$ of exactly the smaller length in
this component. Nested compactness gives a common point $x$, whose
images have allowed prefix and all allowed subsequent digits. This proves
the proposition. To obtain the displayed multiplicative intersection use
$g_j(y)=y/t_j$.

The proof provides a fixed compact set which is quantitatively thin for
all the indicated parameter-size diagnostics and still has the stated
finite affine intersections. The construction is an obstruction to an
inference from parameter size alone, not a representation of $C$ as the
actual scale set of any given pattern and positive-measure set.
