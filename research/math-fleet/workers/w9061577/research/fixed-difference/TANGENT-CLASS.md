# The tangent class at a good prime

Let $C$ be the smooth plane cubic $2j^3+z^3+Aj-z=N$ in characteristic $p>3$ and let $H$ be its hyperplane class. A point $P$ gives the class of $H-3P$ modulo $3\operatorname{Pic}^0(C)$. Changing $P$ only adds a triple. This yields a necessary local condition for rational or integral points. In a two-dimensional finite 3-quotient determining the class up to isomorphism narrows down the eight nonzero classes.

Choose a finite point $(j_0,z_0)$ admitting a finite tangent slope $t_0=-(6j_0^2+A)/(3z_0^2-1)$ and require $q=6j_0+3z_0 t_0^2\ne0$. Write a secant as $z=z_0+t(j-j_0)$ with $h=j-j_0$. After removing the forced root $h=0$, its equation is $a_0h^2+b_0h+c_0=0$, with $a_0=2+t^3$, $b_0=6j_0+3z_0t^2$, and $c_0=6j_0^2+A+(3z_0^2-1)t$. In coordinates $u=t-t_0$, $y=2a_0h+b_0$, this gives $y^2=a u^4+b u^3+c u^2+d u+q^2$. The two points over $u=0$ are the chosen origin $P=(0,q)$ and its tangent residual $Q=(0,-q)$. Thus $Q-P=H-3P$ on the smooth projective model.

The Weierstrass map is
$$X=\frac{2q(y+q)+du}{u^2},\qquad W=\frac{(X^2-4q^2a)u-dX-2q^2b}{2q}.$$
Expanding the quartic gives
$$W^2=X^3+cX^2+(db-4q^2a)X+(q^2b^2+ad^2-4q^2ac).$$
The origin becomes infinity. At $Q$ the coordinates are $X=d^2/(4q^2)-c$, $W=(-dX-2q^2b)/(2q)$. In characteristic greater than three, two isomorphic short Weierstrass models differ by a scaling $(x,y)\mapsto(v^2x,v^3y)$. In the unoriented implementation enumerate all compatible scalings. Retain a proposed class $T$ when $T-\iota(Q)$ is a triple for at least one such isomorphism. If no chosen affine origin is available the implementation falls back to the flex-only condition.

Run `node research/fixed-difference/class-audit.mjs` from the worker directory. It reconstructs 1,258 smooth finite curves for $n=8782$, $0\le r\le40$, $p\le137$, compares the triple test against the direct plane Hessian including infinity, and uses two origins for all 35 nonzero classes with two-dimensional 3-quotient.

The PARI entry point is `w77DiffSieve(n,r,pmax,effort,1)` after reading `search/fibers.gp` and `research/fixed-difference/three-sieve.gp`. A zero survivor count requires a full-rank, 3-saturated generating set and gives a global exclusion of that fixed-difference genus-one fiber. Positive survivor counts do not establish rational or integral points. For the subsequent globally oriented refinement see ORIENTED.md.
