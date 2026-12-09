# Angular obstruction for cross-component displacements

Fix a nontrivial cut of a labeled configuration into a moving set $C$ and its fixed complement $U$. Let $D$ be the diameter and
$$
Z=\{y-x:x\in C,\ y\in U\}.
$$
Assume $1<|c|\le D$ for all $c\in Z$, and assume the squared translation obstruction
$$
\forall c\in Z\quad\exists d\in Z\quad |c-d|^2\ge D^2+|c|. \tag{1}
$$
The statements below are finite consequences of these hypotheses. For a triangle-free diameter counterexample the geometric application uses its relatively contact-maximal triangle-free representative, for which the translation argument supplies (1).

**Arbitrary cuts.** Every $c\in Z$ has some $d\in Z$ with
$$
\cos\angle(c,d)\le\frac{|c|-1}{2D}<\frac12. \tag{2}
$$
In particular $Z$ lies in no closed sector of opening $60^\circ$ with apex at the origin.

To prove (2), put $r=|c|$, choose $d$ from (1), and write $s=|d|>0$. The cosine rule gives
$$
2r\cos\angle(c,d)\le F(s),\qquad
F(s)=s+\frac{r^2-r-D^2}{s}.
$$
The coefficient $r^2-r-D^2$ is strictly negative because $r\le D$ and $r>1$. Thus for $0<s<t$ one has
$$
F(t)-F(s)=(t-s)\left(1-\frac{r^2-r-D^2}{st}\right)>0.
$$
In particular $F(s)\le F(D)=(r^2-r)/D$, proving (2). All vectors in any $60^\circ$ sector make pairwise angles at most $60^\circ$, which contradicts (2).

**Unit-step connected cuts.** Suppose any two elements of $Z$ can be joined within $Z$ by steps of length at most one. Then $Z$ lies in no closed sector with apex zero and opening $120^\circ$.

Suppose such a sector contains $Z$. Rotate the coordinate axes so that its bisector is the positive real axis. The two closed half-sectors have opening $60^\circ$, so (2) shows that $Z$ has a point strictly above the bisector and one strictly below it. Along a unit-step path between them there is a point $c$ with $|\operatorname{Im}c|\le 1/2$. Otherwise a sign change would require a single step with vertical displacement exceeding one.

Let $r=|c|>1$ and $c=(x,y)$. Then $x\ge\sqrt{r^2-1/4}$, since $x>0$ in this sector. Every $d\in Z$ has unit direction $(a,b)=d/|d|$ with $a\ge1/2$ and $|b|\le\sqrt3/2$. Hence
$$
r\cos\angle(c,d)=xa+yb\ \ge\
\frac12\left(\sqrt{r^2-1/4}-\frac{\sqrt3}{2}\right)\
>\frac{r-1}{2}\ \ge\frac{r(r-1)}{2D}.
$$
For the strict middle inequality, $r-\sqrt{r^2-1/4}=1/[4(r+\sqrt{r^2-1/4})]$ is strictly decreasing for $r\ge1$ and equals $1-\sqrt3/2$ at one. The displayed bound for every $d$ contradicts (2) for this $c$.

If $C$ and $U$ each form a connected exact unit-distance graph, the unit-step hypothesis holds: change $x$ along a unit path in $C$ with $y$ fixed, then change $y$ along a unit path in $U$ with $x$ fixed. Thus the $120^\circ$ conclusion applies to the division into the two components of any relatively contact-maximal triangle-free optimizer with **exactly two** unit components. It also applies if the required unit-step connectivity of $Z$ holds by any other argument. For a cut into an arbitrary union of components, (2) still applies without this premise. The result constrains the angular span of cross displacements. A pair of components with wider angular span remains possible under this argument.

The constant $120^\circ$ is asymptotically sharp for the abstract assumptions on $Z$. Fix $D>1$ and set $\theta=\arccos((D-1)/(2D))$. On the radius-$D$ arc of angles $[-\theta,\theta]$ choose finitely many equally spaced sites including both endpoints, with mesh fine enough that successive sites are at most one apart. From any mesh site the farther endpoint has angular separation at least $\theta$ and at most $2\theta<\pi$. Their squared distance is at least $2D^2(1-\cos\theta)=D^2+D$, which is (1). Yet this set fits in a sector of opening $2\theta\to120^\circ$. This example is a set of vectors for the abstract lemma. Its construction does not realize the vectors as the actual cross differences of a diameter optimizer.

## Large optimizers with a linearly separable cut

Suppose the whole configuration lies in $\overline B(o,R)$ with $R<D$, every point of its diameter hull is within distance strictly less than $\rho$ of a site, and both sides satisfy the enclosing-radius obstruction. Thus every disk enclosing either $C$ or $U$ has radius strictly greater than $r_0=D-R-2\rho$. Write $H=D-R$. Assume $r_0>0$. These hypotheses concern the relatively contact-maximal representative. The covering and enclosure estimates for genuine global optimizers are recorded in [the component-barrier note](W57UnitComponentBarrier.md).

If $C$ and $U$ are weakly separated by a line, take coordinates centered at $o$ in which $C$ lies at $x\le a$ and $U$ at $x\ge a$. Both sides are nonempty, so $|a|\le R$. For $a\ge0$, every point $(x,y)$ of $U$ satisfies
$$
(x-a)^2+y^2\le R^2-2ax+a^2\le R^2-a^2.
$$
For $a\le0$ the same inequality holds on $C$. Thus $\sqrt{R^2-a^2}>r_0$, forcing $|a|<G:=\sqrt{R^2-r_0^2}$.

Assume $|a|+\rho<H$ and let $B=\sqrt{H^2-(|a|+\rho)^2}$. The closed disk of radius $H$ about $o$ belongs to the diameter hull. It contains both $(a-\rho,B)$ and $(a+\rho,-B)$. Cover these points by sites $p,q$ within distance strictly less than $\rho$. Their coordinates satisfy $a-2\rho<p_x<a<q_x<a+2\rho$, so $p\in C$ and $q\in U$. They give a cross difference $d=q-p$ with
$$
0<d_x<4\rho,\qquad -d_y>2(B-\rho).
$$
Reversing the signs of the test points' heights produces a second cross difference with $0<d'_x<4\rho$ and $d'_y>2(B-\rho)$.

In particular suppose all cross displacements lie in a sector of opening $\alpha<\pi$. Align its bisector with the positive horizontal axis; the nonnegative horizontal components give the required separating line. If $B>\rho$ then $\alpha>0$ and
$$
\cot(\alpha/2)<\frac{2\rho}{B-\rho}.
$$
When $R=D/2+O(\sqrt D)$ and $\rho=O(\sqrt D)$, we have $G=O(D^{3/4})$ and $H=D/2+O(\sqrt D)$. The fit conditions follow for large $D$. The identity $H-B=(|a|+\rho)^2/(H+B)$ gives $B=D/2+O(\sqrt D)$. Since $\tan((\pi-\alpha)/2)\ge(\pi-\alpha)/2$, the sector opening satisfies $\pi-\alpha=O(D^{-1/2})$. This conclusion holds for every cut into unions of unit components of the chosen representative for which such a sector exists. It requires the global enclosure and covering inputs. The finite $120^\circ$ result above uses only the squared gap and unit-step connectivity.
