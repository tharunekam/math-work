# Independent mathematical review of MO 219357

**Verdict.** The construction in `MO219357.md` gives a counterexample in dimension three, including smooth convergence of the boundaries. Every optimal transformation for alternate members has absolute determinant $1$ or $\sqrt L$, respectively, for a fixed $L>1$. Neither a choice of signs nor a choice of optimal transformation for the limit can make the determinants converge.

The question permits arbitrary invertible real linear transformations and minimizes the dilation factor in $B\subseteq AK\subseteq rB$, where $B$ is the Euclidean unit ball. It asks whether one can choose a transformation for **each** body, including the limit, with convergent transformations or at least convergent determinants. A three-dimensional counterexample disproves the general assertion. Cossarini's 2015 answer suggested alternating two extremal choices and identified the gap in its optimizer classification. It did not establish the smooth-limit assertion treated here. [Original question and answer](https://mathoverflow.net/questions/219357/a-family-of-convex-bodies-in-banach-mazur-position)

## Normalization and the two pinning contacts

For $K=\{F\le1\}$ and $q(v)=\|Av\|^2$, applying $A^{-1}$ to the inner inclusion gives $\{q\le1\}\subseteq\{F\le1\}$. Positive two-homogeneity converts this into $F\le q$. The outer inclusion gives $q\le r^2F$. Every positive-definite quadratic form occurs by taking its positive square root.

Set $\theta=P^2/(P^2+Q^2+z^6)$. The three zero directions of $P$ in the equator, $x=0, y=0, x=y$, are disjoint from the three for $Q$, $x=2y, 2x=-y, x=3y$. Thus $0\le\theta\le1$ on the punctured space. Since $G=(1-\varepsilon\theta)H+z^2$,
$$
 (1-\varepsilon)H+z^2\le G\le S\le q_*\le LG .
$$
Consequently $G/S$ and $G/q_*$ both lie in $[1/L,1]$. Multiplying those bounds by $S(v)$ or $q_*(v)$ proves feasibility of $q=S$ in the minus family and $q=q_*$ in the plus family with $r=\sqrt L$.

In the two vertical planes $x=0$ and $y=0$, both $B(x,y)$ and $P(x,y)$ vanish. Hence $T_a(v)=v$ and $G(v)=S(v)$. In particular $G_a^+(v)=q_*(v)G(v)/q_*(v)=S(v)$ for every nonzero $v$ in these planes; the assigned value at the origin gives the same identity there. The two **other** fixed planes of $T_a$ serve to preserve the equatorial upper contacts.

For $e_1,e_2$, $F(e_i)=1$. For $u=(2,1,0)$ and $w=(-1,2,0)$, $T_a$ fixes the point, $Q=0$, $P\ne0$, and $F(u)=F(w)=5/L$. This yields
$$
 2\le q_{11}+q_{22}=\tfrac15(q(u)+q(w))\le 2r^2/L .
$$
Equality at $r^2=L$ gives $q_{11}=q_{22}=1$ and $q(u)=q(w)=5$, hence $q_{12}=0$. The inner bound in each coordinate vertical plane then gives $2q_{i3}z+(q_{33}-1)z^2\ge0$ for all real $z$. Taking small positive and negative $z$ forces $q_{i3}=0$. At $e_3$ the same inner and outer bounds give $1\le q_{33}\le L$. Thus every optimizer has the form $H+t z^2$, $1\le t\le L$.

For the minus family $B(3,1)=63$. Taking $a=h(10+h^2)^2/63$ sends $v=(3,1,h)$ to the equatorial direction $(3,1,0)$ with $Q=0\ne P$. There $G/S=1/L$, so the outer bound gives $10+th^2\le 10+h^2$. For the plus family $B(1,1)=-3$. Taking $a=-h(2+h^2)^2/3$ sends $v=(1,1,h)$ to $(1,1,0)$, where $P=0$ and $G=q_*=S$. The inner bound gives $2+th^2\ge 2+Lh^2$. Both choices of $a$ tend to zero as $h\downarrow0$. The minus and plus optimizers consequently have $t=1$ and $t=L$. For the limit $F=G$, the sandwich inequalities above show that **every** $t\in[1,L]$ is optimal. This includes all choices for $A_\infty$ in the source question.

## Regularity and the origin

The rational function $H\theta$ is smooth away from zero. Its Hessian has finite operator norm on $S^2$, say $M$. Choosing $0<\varepsilon<\min(1,1/(1+M))$ bounds the smallest eigenvalue of $D^2G=2I-\varepsilon D^2(H\theta)$ below by one there. The numerator $B=x^2y(x-2y)(2x+y)$ has degree five. Thus $T_a$ is odd, homogeneous of degree one, and smooth off zero. Its horizontal projection is unchanged, and it fixes the entire vertical axis, so it takes nonzero vectors to nonzero vectors. Both $D^2G_a^\pm(v)$ depend continuously on $(a,v)$ on a neighborhood of $\{0\}\times S^2$. Sphere compactness gives one interval in $a$ on which both are positive definite, and two-homogeneity extends the bound to every nonzero $v$.

The extension at the origin is continuous since each squared gauge is bounded on $S^2$ and homogeneous of degree two. A line avoiding zero has strictly positive directional second derivative. On a line through zero the restriction is a positive multiple of the square of its parameter, also strictly convex across the origin. The strict-convexity argument uses second derivatives only away from the origin. A positive two-homogeneous squared gauge can have a smooth unit sphere without having a Hessian at the origin.

The radial map $u\mapsto u/\sqrt{G_a^\pm(u)}$ on $S^2$ has smooth inverse given by radial projection on its image. Its denominator stays bounded away from zero. Joint smoothness in $a,u$ on a common neighborhood of the compact sphere yields convergence in every $C^k$ norm to $u/\sqrt{G(u)}$ in both families. Interleaving the families preserves this single smooth limit. Uniform radial convergence also gives Hausdorff convergence of the solid bodies.

Finally $q=A^\mathsf{T}A$ gives $|\det A|=\sqrt{\det q}=\sqrt t$. Thus the stated determinant and uniform-convergence alternatives both fail. The source's normalized-inradius observation can be tested directly as well. The inner contacts give the unit ball as a centered inscribed ball touching the boundary of $AK$. A centrally symmetric convex body containing a ball of radius $s$ about any center contains one of radius $s$ about the origin, by averaging that ball with its negative. Hence the inradius of $AK$ is exactly one. Rescaling by $1/\det A$ gives inradius $1/|\det A|$, which also alternates.
