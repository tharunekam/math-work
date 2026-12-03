# A harmonic extension whose Jacobian vanishes on an open subset

**Question.** For a smooth Riemannian metric on the closed unit ball and a smooth orientation-preserving immersion of that ball into Euclidean space, must the harmonic extension of its boundary values have invertible differential almost everywhere?

**Answer.** No. In dimension three the singular set can contain an open slab in the unit ball. The boundary values in this construction even come from a global smooth diffeomorphism of Euclidean space with Jacobian determinant identically one.

## The functions and their common boundary values

Choose a smooth step function S from ℝ to [0,1] equal to zero on (−∞,0] and equal to one on [1,∞). Define
```math
r(u)=\frac1{32}+\left(u-\frac1{32}\right) S(32u-1),
\qquad q(u)=-\sqrt{r(u)},\qquad \phi(z)=z+q(z^2).
```
For u≤1/32 the radicand is 1/32. For u≥1/32 its second summand is nonnegative. Consequently q is smooth on ℝ. For u≥1/16 the step equals one, so r(u)=u and q(u)=−√u. In particular φ(z)=0 when 1/4<z<1/2.

Write B for the unit ball of ℝ³. Define two smooth maps to Euclidean ℝ³ by
```math
\begin{aligned}
w(x,y,z)&=(x,y,xy+\phi(z)),\\
f(x,y,z)&=(x,y,xy+z+q(1-x^2-y^2)).
\end{aligned}
```
The third component of f is z plus a smooth function of x and y. Its Jacobian matrix is lower triangular with diagonal entries all equal to one, and subtracting the same function yields a global smooth inverse. On the sphere, 1−x²−y²=z², proving w=f there.

## The metric and harmonicity

Set a(z)=−φ″(z)/2. In Cartesian coordinates define
```math
g=\begin{pmatrix}1&-a&0\\-a&1+a^2&0\\0&0&1\end{pmatrix},
\qquad
\sigma=\begin{pmatrix}1+a^2&a&0\\a&1&0\\0&0&1\end{pmatrix}.
```
Both matrices are smooth on all of ℝ³ and gσ is the identity. The determinant of g is one. Its quadratic form on (u,v,t) is (u−av)²+v²+t², strictly positive for every nonzero vector. Thus g defines a smooth Riemannian metric. The harmonic equation for a scalar h is div(σ∇h)=0 because √det(g)=1 and g⁻¹=σ.

The fluxes for the coordinate functions x and y are (1+a²,a,0) and (a,1,0). Each has divergence zero since a depends only on z. For h=xy+φ(z) the flux is
```math
\sigma\nabla h=((1+a^2)y+ax,\; ay+x,\;\phi'(z)).
```
Its divergence is a+a+φ″=0. Hence each coordinate of w is harmonic on the ball. The scalar Dirichlet uniqueness theorem, applied componentwise, identifies w as the harmonic extension of the boundary trace of f. For the formal statement, the explicit map already satisfies all the listed conditions on w.

## Positive volume of the singular set

The matrix of Dw is lower triangular, with diagonal entries 1, 1, and φ′(z). On the slab 1/4<z<1/2, φ is identically zero. Therefore Dw is singular throughout the intersection of this slab with B. This intersection is a nonempty open subset of Euclidean space, so it has positive Lebesgue measure.

## Attribution

Jin and Kazdan give the classical whole-space rank-drop construction with two coordinate components and a third component of the form −xy+φ(z). Their theorem shows that a smooth metric in dimension three permits rank two on one half-space and three on another. The construction above adapts this mechanism by prescribing an orientation-preserving extension of the spherical boundary data and using a determinant-one metric with an explicit polynomial inverse. I found no treatment of this particular boundary condition in their three-page paper or in the later Alessandrini–Nesi discussion. [Original MathOverflow question](https://mathoverflow.net/questions/238755) · [Jin and Kazdan, *Math. Z.* 207 (1991), 535–537](https://doi.org/10.1007/BF02571406) · [Alessandrini and Nesi, “Quantitative estimates on Jacobians for hybrid inverse problems”](https://mmp.susu.ru/pdf/v8n3st2.pdf)
