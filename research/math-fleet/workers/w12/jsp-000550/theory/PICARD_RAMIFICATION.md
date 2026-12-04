# Checking higher ramification on the length-five genus-two quotients

This note tests a proposed way to improve the exponent in a rational-approximation argument after imposing full transport support. It gives an obstruction to that method; it does not compute all rational points or solve the disjoint LCM problem.

Set $t=y/x$, $A=at^5-b$, $B=at^3-b$, and $C=at-b$. The collision product equation is $A x^4-5B x^2+4C=0$. The standard quotient has the affine model
$$
 Z^2=25B^2-16AC
 =9a^2t^6+16ab t^5-50ab t^3+16ab t+9b^2 .
$$
Indeed $Z=2A x^2-5B$. At each of the five places at infinity of the plane quintic the point maps on the quotient to $P_i=(\alpha_i,5B(\alpha_i))$ where $a\alpha_i^5=b$. The sign follows from $A x^2=5B-4C/x^2$. These five points are distinct, Galois conjugate, non-Weierstrass points. A new rational function with extra ramification there would make its values approach their limiting algebraic numbers more rapidly.

**Finite-field test.** On each of the seven curves there is no morphism over $\mathbb Q$ of degree three with ramification index at least two at every $P_i$. There is also no degree-four morphism with ramification index at least three there. For a rational morphism, the Galois conjugacy makes imposing either condition at one $P_i$ equivalent to imposing it at all five.

For $h=2,3$, such a map of degree $h+1$ would have a common fiber line-bundle class $\mathcal L$ in $\operatorname{Pic}^{h+1}$. For every $i$ the fiber containing $P_i$ would give $\mathcal L \sim hP_i+R_i$ for some geometric point $R_i$. Choose a good prime splitting $at^5-b$. The five points then specialize rationally and distinctly. The common rational line-bundle class specializes, and the latter relation persists: the image of the degree-one Abel map of a proper curve is closed. A degree-one effective class has a unique representing point on a genus-two curve, so each resulting $R_i$ is rational over the residue field. Thus a necessary finite test for the map is
$$
 \bigcap_{i=1}^5 \{hP_i+R:R\in C(\mathbb F_p)\}\ne\varnothing
 \quad\hbox{in }\operatorname{Pic}^{h+1}(C_{\mathbb F_p}).
$$

| Ratio $b/a$ | Good split prime | $\#C(\mathbb F_p)$ | Intersection for $h=2$ | Intersection for $h=3$ |
|---:|---:|---:|---:|---:|
| 2 | 151 | 151 | 0 | 0 |
| 3 | 431 | 473 | 0 | 0 |
| 4 | 251 | 280 | 0 | 0 |
| 6 | 31 | 43 | 0 | 0 |
| 12 | 431 | 409 | 0 | 0 |
| 3/2 | 71 | 76 | 0 | 0 |
| 4/3 | 521 | 515 | 0 | 0 |

The standard-library program checks squarefreeness and complete splitting, then uses a rational Weierstrass point to move to a degree-five equation with one point at infinity. Every rational curve point is enumerated. All divisor classes $hP_i+R-(h+1)\infty$ are computed twice, first using Cantor addition and then by directly interpolating the local square-root expansion repeated at $P_i$ and the value at $R$. The resulting reduced Mumford pairs agree for every class, including coincident points, the point at infinity, and hyperelliptic conjugates. The finite exclusions prove the asserted nonexistence of the maps.

For a morphism of degree $d$ on the genus-two curve with ramification index at least $e$ at all five points, Riemann–Hurwitz bounds $5(e-1)\le2d+2$. If $d\ge3$ and $5e/d>3$, only $(d,e)=(3,2),(4,3)$ satisfy these integer inequalities. The table excludes both. The degree-two morphism is the hyperelliptic projection up to a target automorphism; the five marked points are unramified for it. This rules out the geometric contact-to-degree ratio $5e/d>3$ for any rational morphism on these quotient curves. It does not address a different approach to the full-support case.

Reproduce the computations with

    python3 picard_ramification.py

The adjacent JSON records all five residue points and successive intersection sizes for both ramification tests.

The same geometric bound extends to all rational functions on the original plane quintic normalization. Its sign involution $\sigma:(x,y)\mapsto(-x,-y)$ fixes the five points at infinity. These are simple smooth points at infinity and $\sigma$ sends the local parameter $1/x$ to its negative, so the quotient map has ramification index two there. Let a degree-$D$ function $f$ have ramification at least $t$ at all five points, and postcompose by a rational target automorphism so its values there are finite. The difference $f-f\circ\sigma$ vanishes to order at least $t$ at each. If it is nonzero, its poles have total degree at most $2D$, so $5t\le2D$. Thus whenever $5t/D>2$, the function must descend to the quotient. Its degree and actual local ramification indices are then twice the corresponding numbers on the quotient. The finite-field exclusion above gives $5t/D\le3$ for every rational function on the original curve as well.

## The sharp geometric ratio is five halves

The three remaining quotient profiles exceeding $5/2$ after the preceding tests are $(d,e)=(5,3),(7,4),(9,5)$. Indeed $5e\le2d+7$ gives $d<14$ whenever $5e/d>5/2$. Listing integers $2\le d\le13$, imposing $e\le d$, and applying the previous exclusions leaves just these three. At degree two the five non-Weierstrass points have index one, so the hyperelliptic projection attains $5e/d=5/2$.

For each remaining profile the finite-field computation ruled out a complete pencil over the same split good prime used above. This proves that **the maximum geometric ratio $5t/D$ over rational functions of degree $D$ on the plane quintic with local ramification $t$ at its five infinity points is exactly $5/2$**. The center slope $y/x$ attains it. This is an obstruction to increasing the ramification-to-degree ratio by a new rational coordinate. It does not assert an effective irrationality measure, compute Mordell–Weil ranks, or resolve the original LCM question.

### Why the finite test suffices

For each possible class $\mathcal L$ in $\operatorname{Pic}^d$ write $K_i=H^0(\mathcal L(-eP_i))\subset H^0(\mathcal L)$. A morphism of degree $d$ with the required ramification supplies a two-dimensional subspace $S\subset H^0(\mathcal L)$ such that $S\cap K_i\ne0$ for every $i$. These are closed incidence conditions. At good reduction the Picard class specializes, and since $d>2g-2$ the spaces of sections have constant dimension and commute with base change. A pencil specializes to a two-dimensional subspace by properness of the relative Grassmannian. The vanishing of its required jets persists, even if the limiting pencil acquires base points. Thus a rational pencil in characteristic zero requires a rational point of this larger incidence problem after reduction at the indicated prime.

### Explicit enumeration of the line bundles and sections

On the model $z^2=f(u)$, $\deg f=5$, use the rational Weierstrass point at infinity. A degree-$d$ class has a unique representative
$$
 E+(d-j)\infty,\qquad j\le2,
$$
where $E$ is the reduced divisor represented by a Mumford pair $(U,V)$ with $U$ monic of degree $j$, $\deg V<j$, and $U\mid f-V^2$. The case $j=0$ is the identity. Linear pairs are enumerated from affine curve points. For a quadratic $U=u^2+b_1u+c_1$, let $r_0+r_1u$ be the remainder of $f$ modulo $U$. To find every $V=t+su$, take $s=0$ separately. If $s\ne0$, its square $w=s^2$ must solve
$$
 (b_1^2-4c_1)w^2+(2b_1r_1-4r_0)w+r_1^2=0,\qquad
 t=(r_1+b_1w)/(2s).
$$
All square roots in the residue field are enumerated. Repeated factors of $U$ are included.

Multiplying sections by $U$ identifies a basis for $H^0(\mathcal L)$ with the following functions:
$$
 Uu^\ell\quad(0\le\ell\le\lfloor(d+j)/2\rfloor-j),\qquad
 (z+V)u^\ell\quad(0\le\ell\le\lfloor(d+j-5)/2\rfloor).
$$
Indeed numerators have pole order at infinity at most $d+j$. To have the allowed finite poles after division by $U$, the numerator must vanish at the conjugate divisor of $E$. For $A(u)+B(u)z$ this is $A-BV\equiv0\pmod U$, giving the displayed basis; at a Weierstrass point the congruence and local vanishing agree. There are $d-1$ functions, as also follows from Riemann–Roch.

At a marked point $(u_i,z_i)$, which has $z_i\ne0$, expand this basis using the square-root series of $f(u_i+t)$ with prescribed constant term $z_i$. Multiplication by $U$ means a numerator must vanish to order $e+m_i$ where $m_i$ is the multiplicity of the *hyperelliptic conjugate* of $P_i$ in $E$. In particular, if $E$ contains $P_i$ itself the allowed pole cancels exactly that part of the vanishing order of $U$. Kernel computation supplies all the subspaces $K_i$.

### Testing every pencil without enumerating the entire Grassmannian

For every class in the table there are three pairwise disjoint $K_i$, denoted $K_1,K_2,K_3$ after a permutation. For $S$ meeting the first two, $S$ must be the span of one line from each. Meeting $K_3$ then requires a nonzero $w=u+v\in K_3$, with $u\in K_1$ and $v\in K_2$. Because the three spaces are pairwise disjoint, each projective solution $[u,v,w]$ of $u+v-w=0$ gives a well-defined plane $S=\langle u,v\rangle$. Enumerating the projective lines of this kernel includes every candidate. Each is checked against the two remaining $K_i$ by matrix rank. All tests finished with zero surviving pencils, and no unresolved cases.

| Ratio | Prime | Degree-$d$ classes, for each tested $d$ |
|---:|---:|---:|
| 2 | 151 | 22,892 |
| 3 | 431 | 204,638 |
| 4 | 251 | 70,688 |
| 6 | 31 | 1,383 |
| 12 | 431 | 176,019 |
| 3/2 | 71 | 5,292 |
| 4/3 | 521 | 268,260 |

The class counts are independently checked by counting points on the curve over both $\mathbb F_p$ and $\mathbb F_{p^2}$. If these counts are $N_1,N_2$, then $\#\operatorname{Jac}(C)(\mathbb F_p)=(N_1^2+N_2)/2-p$, by the degree-two Abel map and its one exceptional hyperelliptic pencil. A planted positive control uses a genus-two model with known function $z$ of degree five and five marked finite critical points of index at least two. The program checks that a qualifying pencil survives in this control.

Run the following after the earlier Picard script; the computational pencil code requires a C++17 compiler.

    python3 picard_pencil_inputs.py
    python3 verify_picard_pencils.py

The results files list all 21 runs, the independent Jacobian cardinalities, and the positive control. None of these negative map results excludes full-occupation integer points.
