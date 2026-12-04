# Removing the smallest edge from Wästlund’s matching transform

Let $1\le k\le n\le m$. Write $C$ for the minimum cost of a $k$-matching in an $m\times n$ array of independent rate-one exponentials, $F(z)=\mathbb E e^{zC}$, and $R=mn/k$. Let $Y$ be the same minimum in an array with entry $(1,1)$ set to zero and all other entries independent rate-one exponentials. Write $H(z)=\mathbb E e^{zY}$ wherever this expectation converges absolutely. Transposing the cost array handles $m<n$.

## Factorization and exact domain

For $\operatorname{Re}z<R$,

$$
F(z)=\frac{H(z)}{1-z/R}.
$$

If $k=1$, then $Y=0$, $H=1$, and this is the familiar exponential-minimum formula, including the $1\times1$ array. If $k\ge2$, set

$$
 B=\frac{m(n-1)}{k-1}.
$$

Then $e^{zY}$ is absolutely integrable exactly when $\operatorname{Re}z<B$, and $H$ is holomorphic on that half-plane. The inequality $B>R$ holds exactly when $k<n$. In this case the displayed quotient gives a meromorphic continuation of $F$ to $\operatorname{Re}z<B$, with a simple pole at $R$ and residue $-R H(R)<0$. In either case $H$ and $F$ have the same zeros inside the conjectured open disk. Continuation outside the original convergence domain is understood in the analytic sense. Since $Y\ge0$ and $kS$ in the factorization below is exponential of rate $R$, $\mathbb E e^{tC}=\infty$ for every real $t\ge R$, including equality. For $\operatorname{Re}z\ge R$ the registered Lean `momentGF` therefore returns zero by the nonintegrable case of the totalized Bochner integral.

**Proof of the factorization.** Almost surely the smallest edge is unique. On the chamber where it occupies a fixed position $e$, let $s$ be that entry and $b_f=a_f-s$ for $f\ne e$, with $b_e=0$. This linear change of variables has absolute Jacobian one. On $s\ge0$, $b_f\ge0$, the density in these coordinates is

$$
e^{-mn s}\prod_{f\ne e}e^{-b_f}.
$$

Thus each chamber has probability $1/(mn)$. Conditional on the chamber, $s$ has the exponential law of rate $mn$ and is independent of the independent unit exponential coordinates $b_f$. Every $k$-matching uses exactly $k$ edges, so $C(a)=ks+C(b)$. Row and column permutations give $C(b)$ the same law $Y$ for each chamber. Consequently $C\overset{d}=kS+Y$, with $S\sim\operatorname{Exp}(mn)$ independent of $Y$. Taking expectations gives the claimed formula once integrability is established below. The chamber calculation also works with the empty product in dimension one.

**Upper bound.** Assume $2\le k\le n\le m$. First select $k-1$ columns uniformly among the $n-1$ columns other than column 1. Assign them injectively and uniformly to $k-1$ distinct rows. Add an edge in column 1. Use row 1 when available, and otherwise choose uniformly from unused rows. The construction always has an available row since $k\le m$. Every edge outside column 1 appears with probability

$$
p=\frac{k-1}{m(n-1)}.
$$

The probability that row 1 has already been used is $(k-1)/m$. Given this event, the final choice is symmetric among the $m-1$ other rows. Thus each edge other than $(1,1)$ in column 1 appears with probability $(k-1)/(m(m-1))\le p$. Averaging the constructed matching cost for any deterministic nonnegative array $b$ with $b_{11}=0$ yields

$$
0\le C(b)\le p\sum_{f\ne(1,1)} b_f.
$$

It follows that $\mathbb E e^{tY}<\infty$ for $0\le t<1/p=B$. Negative $t$ also give integrability since $Y\ge0$.

**Sharpness.** A $k$-matching uses at least $k-1$ entries outside column 1. The minimum $V$ of these $m(n-1)$ free coordinates has the exponential law of rate $m(n-1)$, so $Y\ge(k-1)V$. Hence $\mathbb E e^{tY}=\infty$ for every $t\ge B$, including equality. Since $|e^{zY}|=e^{(\operatorname{Re}z)Y}$, this proves the exact absolute-convergence claim. Holomorphy on the open half-plane follows by exponential domination on each compact subset, using a real exponent strictly between its largest real part and $B$. Finally $B-R=m(n-k)/(k(k-1))$, and $H(R)>0$ whenever $R<B$.

## An explicit zero-free region near the first pole

For $k\ge2$, put $d=mn-1\ge3$. The forced-zero transform is nonzero whenever $z=a+ib$ satisfies

$$
a<B,\qquad |b|<(B-a)\tan(\pi/d).
$$

In particular, when $k<n$, the analytically continued $F$ has no zeros in the punctured disk

$$
0<|z-R|<(B-R)\sin(\pi/d).
$$

This gives zero exclusion inside the conjectured disk wherever these regions intersect it. Points across the line $\operatorname{Re}z=R$ refer to the analytic continuation.

**Proof.** Let $T$ be the sum of the $d$ free exponential coordinates and let $U$ be the coordinate vector divided by $T$. The product density in radial-simplex coordinates is proportional to $t^{d-1}e^{-t}\,dt\,du$, so $T\sim\operatorname{Gamma}(d,1)$ is independent of $U$. By homogeneity, $Y=T W$ where $W=C(U)$. The deterministic bound just proved gives $0\le W\le1/B$. Conditional gamma integration yields

$$
H(z)=\mathbb E(1-zW)^{-d}\qquad (\operatorname{Re}z<B).
$$

For $b\ge0$, the unwrapped arguments of these inverse powers lie between zero and $d\arctan(b/(B-a))$, since $bw/(1-aw)$ increases with $w\in[0,1/B]$. The hypothesis makes the interval shorter than $\pi$. Rotation by the negative of its midpoint gives strictly positive real part for each integrand and hence for its expectation. Complex conjugation covers $b<0$. When $R<B$, the distance from $R$ to either boundary ray of this region is $(B-R)\sin(\pi/d)$.

## Handoff and attribution

This is an ordinary mathematical proof for the existing `arxiv-2602.07563` project. The remaining global conjecture is the exclusion of every zero of $H$ from $|z|<R$. No Lean checker was run for this note. Wästlund’s pole denominator, the prior $k=1$ cone reduction and w08’s endpoint numerator calculation are existing results. The calculation above gives an independent argument directly from the defining integral, a sharp forced-zero bound and a local zero-exclusion estimate. No literature-priority claim is made.

- [Registered statement, canonical source copy](https://github.com/tharunekam/math-work/blob/c553f8934821ffbee3e332ab45d1e6b2c5a12ac5/research/math-fleet/workers/w08/runs/20261203T2155Z-resume/wastlund/statement.lean)
- [w08’s existing proof tasks](https://github.com/tharunekam/math-work/blob/c553f8934821ffbee3e332ab45d1e6b2c5a12ac5/research/math-fleet/workers/w08/runs/20261203T2155Z-resume/wastlund/evidence/desk-plan.txt)
- [Existing endpoint calculation from the queue recurrence](https://github.com/tharunekam/math-work/blob/c553f8934821ffbee3e332ab45d1e6b2c5a12ac5/research/math-fleet/workers/w08/runs/20261203T2155Z-resume/wastlund/queue/recovery/pole-value.md)
- [Existing $k=1$ cone argument and three-obligation reduction](https://github.com/tharunekam/math-work/blob/c553f8934821ffbee3e332ab45d1e6b2c5a12ac5/research/math-fleet/workers/w08/runs/20261203T2155Z-resume/publication/arxiv-2602.07563.R1.lean)
