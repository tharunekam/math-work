# A harmonic Dirichlet extension with Jacobian zero on an open ball

**Theorem.** There is a smooth Riemannian metric $g$ on the closed unit ball of $\mathbb R^3$ and a smooth orientation-preserving diffeomorphism $f$ of $\mathbb R^3$ such that the $g$-harmonic extension of $f$’s boundary values has rank two throughout the open ball of radius $1/16$ about $(0,0,3/8)$. Moreover, $\det Df=1$ everywhere. This gives a negative answer to MathOverflow 238755. [Original question](https://mathoverflow.net/questions/238755)

## Smooth profile

Let $S$ be the smooth step function used by Mathlib as `Real.smoothTransition`. Explicitly, put $H(t)=e^{-1/t}$ for $t>0$ and $H(t)=0$ for $t\leq 0$, and take $S(t)=H(t)/(H(t)+H(1-t))$. The denominator is positive for all $t$. The function $S$ takes values in $[0,1]$, equals zero for $t\leq 0$, and equals one for $t\geq 1$.

Define
$$
r(u)=\frac{1}{32}+\left(u-\frac{1}{32}\right)S(32u-1),
\qquad q(u)=-\sqrt{r(u)},
\qquad \phi(z)=z+q(z^2).
$$
For $u\leq 1/32$ we have $r(u)=1/32$. For $u>1/32$ the second summand is nonnegative. Thus $r$ is smooth and bounded below by $1/32$, so $q$ and $\phi$ are smooth on the whole real line. For $u\geq 1/16$, the step equals one and $q(u)=-\sqrt{u}$. If $1/4<z<1/2$, then $1/16<z^2<1/4$ and $\phi(z)=z-\sqrt{z^2}=0$. [Pinned Mathlib definition](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean)

## Matching Dirichlet data

Write $B=B(0,1)$ and define
$$
\begin{aligned}
w(x,y,z)&=(x,y,xy+\phi(z)),\\
f(x,y,z)&=(x,y,xy+z+q(1-x^2-y^2)).
\end{aligned}
$$
With $h(x,y)=xy+q(1-x^2-y^2)$, the inverse of $f$ is $(X,Y,Z)\mapsto(X,Y,Z-h(X,Y))$. Its differential is lower triangular with all diagonal entries equal to one, so $f$ is a global orientation-preserving diffeomorphism with $\det Df=1$. On $\partial B$, the equation $1-x^2-y^2=z^2$ gives $w=f$.

## The metric and the harmonic map

Set $a(z)=-\phi''(z)/2$. In Cartesian coordinates define
$$
g=
\begin{pmatrix}
1&-a&0\\-a&1+a^2&0\\0&0&1
\end{pmatrix},
\qquad
\sigma=
\begin{pmatrix}
1+a^2&a&0\\a&1&0\\0&0&1
\end{pmatrix}.
$$
Their entries are smooth, $g\sigma=I$, and $\det g=1$. The quadratic form of $g$ on a vector $(u,v,t)$ is $(u-av)^2+v^2+t^2$, strictly positive for every nonzero vector. Thus $g$ is a smooth Riemannian metric on $\mathbb R^3$ and on $\overline B$.

For a scalar function $s$, the Laplace–Beltrami operator in these coordinates reduces to $\Delta_gs=\operatorname{div}(\sigma\nabla s)$. For $s=x$ and $s=y$, the respective fluxes are $(1+a^2,a,0)$ and $(a,1,0)$. Both divergences vanish because $a$ depends only on $z$. For $s=xy+\phi(z)$ the flux is
$$
\sigma\nabla s=\big((1+a^2)y+ax,\;ay+x,\;\phi'(z)\big).
$$
Its divergence is $a+a+\phi''=0$. Therefore $w$ is harmonic as a map from $(B,g)$ to Euclidean $\mathbb R^3$. It is smooth on $\overline B$ and has the prescribed trace. Uniqueness for the scalar Dirichlet problem, applied to each coordinate, identifies $w$ with the harmonic extension.

## An open ball of singular points

On $1/4<z<1/2$, the map is $w(x,y,z)=(x,y,xy)$ and its differential has rank exactly two. Set $c=(0,0,3/8)$. If $p=(x,y,z)$ satisfies $\lVert p-c\rVert<1/16$, then
$$
\lVert p\rVert<1/16+3/8=7/16<1,
\qquad |z-3/8|<1/16.
$$
It follows that $5/16<z<7/16$, inside the indicated slab. The open ball $B(c,1/16)$ lies in $B$ and has positive three-dimensional Lebesgue measure. The singular set of the harmonic extension therefore has positive measure.

## Prior work and formal verification

Zhiren Jin and Jerry Kazdan constructed a smooth metric on $\mathbb R^3$ and a harmonic map of the form $(x,y,-xy+\psi(z))$ whose rank drops on an open half-space. The construction above uses their rank-drop mechanism. The additional ingredient for this Dirichlet question is the explicit smooth shear $f$, whose restriction to the unit sphere agrees with $w$ and whose determinant equals one throughout the ball. [Jin and Kazdan, *On the rank of harmonic maps*, Math. Z. **207** (1991), 535–537](https://doi.org/10.1007/BF02571406)

The Lean formalization proves `OMA.disproof : ¬ (type_of% @OMA.S_mo_238755.main)` against the statement formalized by @leonidasbuechler. The compiled proof source has SHA-256 `45dc6b72eb110f162c7327f054620e870be08bd44ded26292b8d612cb2e69cad`. [Registered statement](https://github.com/lefttosolve2/open-math-agents/pull/120660) · [Immutable Lean source](https://github.com/tharunekam/math-work/blob/3dfe4f6a69cfdbc0f446ff9aac3be3ada612ed49/research/math-fleet/workers/w10/runs/20261203T074918Z-fresh-root/mo238755/Counterexample.lean) · [Kernel verification](https://github.com/tharunekam/math-work/actions/runs/47087119350)
