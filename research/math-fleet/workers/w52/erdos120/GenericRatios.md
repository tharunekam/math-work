# A common compact witness for a comeager family of superlacunary patterns

Use the sup-norm topology on
$$
X=\{r\in c_0(\mathbb N,\mathbb R):0<r_n<1\text{ for every }n\}.
$$
For $r\in X$ put $a_0(r)=1$, $a_{n+1}(r)=r_na_n(r)$, and
$A(r)=\{a_n(r):n\ge0\}$. This sequence is strictly decreasing, tends to zero,
and its consecutive ratios tend to zero. Each map $r\mapsto a_n(r)$ is
continuous, since it is a finite product of coordinate evaluations.
The space $X$ is a $G_\delta$ in the complete metric space $c_0$, hence is
completely metrizable and Baire.

**Theorem.** There is a dense $G_\delta$ set $R\subset X$ and a sequence
of compact sets $K_J\subset[0,1]$ with $|K_J|\to1$ such that, for every
$r\in R$, **every** $K_J$ avoids all affine copies of $A(r)$ with nonzero
slope. The witnesses do not depend on the choice of $r\in R$.

## Proof using finite blocks

Choose $q_j\in(0,1)$ tending to zero. As proved in SuperlacunaryBlocks.md,
the geometric case of Erdős similarity and compactness give a one-periodic
closed set $P_j$ with $|[0,1]\setminus P_j|<2^{-j-2}$, a finite length
$L_j\ge1$ and $\rho_j>0$. Whenever $|z_n-q_j^n|<\rho_j$ for $1\le n\le L_j$,
no translate of $s\{z_1,\ldots,z_{L_j}\}$ lies in $P_j$ for
$1/j\le|s|\le j$.
[Geometric theorem, OpenAI (2026)](https://github.com/openai/math/tree/main/preprints/The-geometric-case-of-the-Erdos-similarity-conjecture-October-5-2026)

For each $N\ge1$ define
$$
V_N=\bigcup_{j\ge N}\bigcup_{p\ge0}
\bigcap_{n=1}^{L_j}\{r\in X: |a_{p+n}(r)-q_j^n|<\rho_j\}.
$$
The conditions are strict and depend on finitely many coordinates, so
$V_N$ is open. To prove density, take $r\in X$ and $\varepsilon>0$. Put
$e=\min(\varepsilon/3,1/3)$ and choose $p$ so that $r_i<e$ for every
$i\ge p$. At this point $a_p(r)>0$ is fixed. Choose $j\ge N$ sufficiently
large for $q_j<e$ and $q_j<a_p(r)e$. Preserve the coordinates before
$p$, set $r'_p=q_j/a_p(r)$, and set the next $L_j-1$ coordinates of
$r'$ equal to $q_j$. Restore the old coordinates thereafter. All modified
entries of both sequences belong to $(0,e)$, so
$\|r-r'\|_\infty<\varepsilon$, and the finite edit stays in $X$. By
construction $a_{p+n}(r')=q_j^n$ for $1\le n\le L_j$, which puts
$r'$ in $V_N$. In particular no scale denominator needs to be chosen
after seeing $r$.

By Baire's theorem $R=\bigcap_{N\ge1}V_N$ is dense and $G_\delta$. Take
$$
K_J=[0,1]\cap\bigcap_{j\ge J}P_j .
$$
It is compact and $|[0,1]\setminus K_J|\le\sum_{j\ge J}2^{-j-2}$.
For $r\in R$ an unbounded set of $j$ has a finite block of the required
accuracy. Given a putative copy of $A(r)$ in $K_J$ with slope $s\ne0$,
choose one such $j\ge J$ with $1/j\le |s|\le j$. The copy would place
that block in $P_j$, contradicting its definition. This proves the theorem.

## A direct density argument for a fixed compact set

More generally, suppose a compact $K$ avoids every nonzero affine copy of
every geometric sequence $\{q_j^n:n\ge1\}$, where $q_j\to0$. Then the
set of $r\in X$ for which $K$ avoids $A(r)$ is itself dense $G_\delta$.

For each compact parameter box $[-m,m]\times([-m,-1/m]\cup[1/m,m])$ the
set of ratios admitting a copy in $K$ with those parameters is closed.
Indeed the copy constraints are closed on $X$ times the compact box,
and projection along a compact factor is closed. Its complement is
dense. In an arbitrary ratio ball keep a prefix up to an index where
all subsequent ratios are less than a third of the radius, then choose
$q_j$ equally small. In an auxiliary infinite continuation make all
remaining ratios equal $q_j$. The resulting tail is an affine copy
of the fixed geometric pattern, hence embeds in $K$ for none of the
parameters in the box. Compactness already excludes a finite prefix
of this continuation uniformly on the box. Retain only those finitely
many modified ratios and restore the original tail. The resulting
point of $X$ lies in the given ball and outside the closed copy set.
The infinite auxiliary continuation need not lie in $X$. Only its finite
prefix is used to perturb a point of that space. Intersect the open dense
complements over $m$.

Such a $K$ of arbitrarily large measure exists by intersecting the compact
witnesses for the individual $q_j$ with summable measure losses; the
countable-family corollary of Jiang and Xi also applies. This gives a
second argument for the common-witness assertion by taking countably
many tolerances and intersecting the corresponding dense $G_\delta$ sets.
[Jiang and Xi (2026)](https://arxiv.org/abs/2610.11449)

Gallagher, Lai and Weber's generic universality varies the class of
ambient target sets. Here the topology is on the ratio sequences of
the patterns, and the witnesses are compact positive-measure sets.
The cited source establishes a different quantifier statement. No
historical priority is asserted for the deduction above.
[Gallagher, Lai and Weber (2022)](https://arxiv.org/abs/2207.03077)

A comeager family in this topology need not contain an individually
specified superlacunary sequence. This result leaves the universal
quantifier in the original conjecture open.
