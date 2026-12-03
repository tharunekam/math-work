# A harmonic extension can lose rank on an open set

**The answer to Asaf Shachar’s question is no.** In the three-dimensional unit ball there is a smooth Riemannian metric and a smooth orientation-preserving immersion whose harmonic extension has rank two throughout an open subset of the interior. The boundary data even extend to a global diffeomorphism of ℝ³ with Jacobian determinant one. [Original question](https://mathoverflow.net/questions/238755/are-harmonic-mappings-non-singular-outside-a-set-of-measure-zero)

Choose a smooth real function $q$ equal to $-\sqrt u$ for $1/16<u<1/4$. Write $\phi(z)=z+q(z^2)$, and set
$$
w(x,y,z)=(x,y,xy+\phi(z)),\qquad
f(x,y,z)=(x,y,xy+z+q(1-x^2-y^2)).
$$

| Requirement in the question | How the example meets it |
|---|---|
| Smooth Riemannian metric on the closed ball | For $a(z)=-\phi''(z)/2$, the metric has quadratic form $(u-av)^2+v^2+t^2$ at a tangent vector $(u,v,t)$. It is smooth and positive definite everywhere, with determinant one. |
| Smooth orientation-preserving immersion $f$ | The third coordinate is $z$ plus a smooth function of $x,y$. Subtracting that function gives the inverse, and $\det Df=1$. |
| Agreement on the whole boundary | The sphere satisfies $z^2=1-x^2-y^2$, so $w=f$ there. |
| Harmonic extension | The map $w$ is globally smooth. The metric Laplacian vanishes on $x$ and $y$. On $xy+\phi(z)$ it equals $a+a+\phi''=0$. Uniqueness for the scalar Dirichlet problem identifies each component with its harmonic extension. |
| Singularity on a set of positive measure | When $1/4<z<1/2$, $\phi(z)=0$ and $w(x,y,z)=(x,y,xy)$. Its first two coordinates have independent differentials and its vertical derivative vanishes. The singular set contains the ball of radius $1/16$ centered at $(0,0,3/8)$. |

The rank-loss construction adapts Jin and Kazdan’s three-dimensional example. The spherical identity supplies the orientation-preserving extension of its boundary values. [Jin and Kazdan, *On the rank of harmonic maps*](https://doi.org/10.1007/BF02571406)

The Lean declaration `OMA.disproof` proves the negation of the exact registered theorem `OMA.S_mo_238755.main`. It instantiates the universal dimension with three, supplies every hypothesis, and contradicts its conclusion about Lebesgue volume on the open unit ball. The full development compiled in Lean 4.33.1 using only `propext`, `Classical.choice`, and `Quot.sound`. [Pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/a863f1f4d19cd28d108a7c9d19934c556da2caff/statements/mo-238755.lean) · [Kernel verification run](https://github.com/tharunekam/math-work/actions/runs/47087119350)
