# Planar graphs and their scalar components over the field of three elements

Let $V=\mathbb F_3^3$ and $F:V\to V$ be an arbitrary function. For a fixed nonzero $a\in V$, write $m_a(y)$ for the number of $x$ satisfying $F(x+a)-F(x)=y$. A difference of two graph points with first coordinate $a$ has the form ((a,F(x+a)-F$x$)). Thus the graph is a $(27,27,27,1)$ relative difference set with forbidden subgroup $\{0\}\times V$ exactly when every $m_a(y)=1$. Equivalently, each nonzero derivative is a permutation.

Choose representatives of the 13 one-dimensional subspaces of the dual of $V$. If the derivative is a permutation then the scalar derivative for each chosen functional takes each of its three values nine times. Conversely, balanced scalar derivatives give total derivative multiplicity nine in each affine hyperplane of $V$. The 13 affine planes through a fixed $y$ count $y$ thirteen times. Each other point occurs on four of them, since $y-z$ has a two-dimensional annihilator. Counting the points with multiplicity gives

```text
13 × 9 = 13 m_a$y$ + 4 (27 − m_a$y$).
```

Therefore $m_a(y)=1$. It suffices to examine one sign of each input direction too, because $D_{-a}F(x)=-D_aF(x-a)$. This argument includes every nonlinear function on these coordinates.

A scalar $g:V\to\mathbb F_3$ has balanced derivatives in every nonzero direction precisely when it is ternary bent. With $\zeta=e^{2\pi i/3}$, its autocorrelation is (C$a$=\sum_x \zeta^{g(x+a)-g$x$}). The three derivative multiplicities are equal precisely when $C(a)=0$, since the minimal polynomial of $\zeta$ is $1+X+X^2$. The Fourier transform of $C$ is the squared magnitude of the Walsh transform of $g$, so $C(0)=27$ and vanishing at all other inputs is equivalent to constant squared magnitude 27.

Consequently one may enumerate three-dimensional subspaces of scalar functions all of whose nonzero elements are bent. Given $F$, take the span of its three components. Conversely, a basis of such a span defines $F$. Adding any vector-valued affine map only translates the values of each derivative, so normalizing component functions modulo affine terms preserves this test. Each basis of the same three-dimensional component space gives an invertible linear change of output coordinates.

This reduction applies to a projected 27-point set when it is a graph over a three-dimensional base and has unique differences outside the vertical subspace. A bare aperiodic marked plane alone supplies a different intersection bound and does not assert that its projections have these graph and difference properties.

Published context: A. Pott, K.-U. Schmidt and Y. Zhou, *Semifields, relative difference sets, and bent functions*, §§4, 7, https://arxiv.org/abs/1401.3294 (DOI 10.1515/9783110317916.161). A. V. Sokolov reported 155,844 ternary scalar bent functions of three variables modulo affine terms, or 12,623,364 before that normalization, in *Synthesis method of ternary bent-functions of three variables*, https://doi.org/10.15588/1607-3274-2020-1-9. The scalar count is a published comparison value for an independent enumeration.
