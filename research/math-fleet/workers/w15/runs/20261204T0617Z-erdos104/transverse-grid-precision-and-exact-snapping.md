# A full additive grid with sub-spacing errors and no exact three-rich unit circle

Fix three radial line segments around $e_1=(1,0)$, $e_2=(0,1)$ and $e_3=(1,1)/\sqrt2$ on the unit circle. For each even $m\ge4$ and each prescribed $\eta>0$, there is a rational set of $4m-1$ distinct marks on these supports with all the following properties.

* No unit circle anywhere contains three marks.
* There are $m^2$ distinct candidate unit circles $C_{ij}$ indexed by $0\le i,j<m$. Each contains $A_i$ and $B_j$ exactly. The third mark $D_{i+j}$ has distance less than $\eta\,\Delta$ from its designated circle, where $\Delta$ is the smaller of the minimum pairwise mark spacing and the minimum pairwise center spacing.
* Every cross-role pair appears in at most one designated triple. A subfamily on $3m-1$ marks has at least $(3m^2-2m)/4$ triples and minimum degree $m/2$. The assigned radius directions of the three roles make angles uniformly separated from zero and $\pi$. The angle bound is independent of $m$ and $\eta$.

The construction allows $\eta$ to decrease at any prescribed rate with $m$. Its marks in each role approach one another as the grid shrinks. It imposes no fixed lower bound on their absolute spacing.

## A center chart and two estimates

Write $A=(1+a)e_1$ and $B=(1+b)e_2$. For $(a,b)$ near $(0,0)$ there is a unique common unit-circle center $\Phi(a,b)$ near the origin. The implicit equations are $|A-\Phi|^2=|B-\Phi|^2=1$. The differential in the center variables at zero is $-2I$. Implicit differentiation in $a,b$ gives $D\Phi(0,0)=I$. Equivalently, with $u=B-A$, the branch is

$$
\Phi(a,b)=\frac{A+B}{2}+
\sqrt{1-\frac{|u|^2}{4}}\frac{Ju}{|u|},
$$

where $J$ rotates by $90$ degrees. On a sufficiently small convex box, $\|D\Phi-I\|\le1/4$. Integrating along a segment gives both a $3/4$ lower and a $5/4$ upper Lipschitz bound for $\Phi$.

The circle centered at $c=\Phi(a,b)$ meets the third segment at $(1+f(a,b))e_3$, where

$$
f(a,b)=e_3\cdot c+\sqrt{1-|c|^2+(e_3\cdot c)^2}-1.
$$

This analytic function has $f(0,0)=0$ and $Df(0,0)=(1,1)/\sqrt2$. Bounded second derivatives on a smaller closed box give an absolute $K$ with

$$
|f(a,b)-(a+b)/\sqrt2|\le K(a^2+b^2).
$$

As a separate check, if $c=(u,v)$ then $u=a+v^2/2+O(v^4)$ and $v=b+u^2/2+O(u^4)$. Substitution yields the quadratic correction $(a^2+b^2)/(2\sqrt2)-(a-b)^2/4$. In the limiting chart the role directions are $e_1,e_2,e_3$, whose smallest angle is $\pi/4$.

## Sampling and exact avoidance

Initially place $A_i$ at $a_i=ih$, $B_j$ at $b_j=jh$, and $D_k$ at third coordinate $d_k=kh/\sqrt2$ for $0\le k\le2m-2$. Select $h>0$ with $mh$ inside the chart. Perturb each one-dimensional coordinate by less than $h^2$. Do this one mark at a time. Through any pair of already placed distinct marks there are at most two unit circles, and a unit circle has at most two intersections with the straight support of the new mark. Excluding all these finitely many positions leaves a dense set of rational-coordinate choices on that support. The three supporting lines have rational slopes, including the diagonal. The resulting set has no exact three-rich circle, including circles through marks on repeated supports.

Define $C_{ij}$ using the perturbed $a_i,b_j$ and the same branch $\Phi$. For small enough $h$, distinct input grid pairs are at least $h-2h^2$ apart and the center spacing is at least $h/2$. Marks on the third segment are at least $h/\sqrt2-2h^2$ apart. Marks on different segments stay a fixed distance apart. Thus $\Delta\ge h/2$. The designated third mark differs from the actual third intersection along its ray by at most $K'm^2h^2$ for an absolute $K'$. It follows that its distance to $C_{ij}$ is less than $\eta\Delta$ upon taking $h<\eta/(2K'm^2)$. All the designated circles still contain exactly two marks.

The sum label is shared by many cells, and a row-column, row-diagonal, or column-diagonal pair determines at most one cell. Put $m=2s$ and keep $s\le i+j\le3s-2$. The remaining $2s-1$ diagonals each have at least $s+1$ cells, and every row and column has at least $s$ cells. Deleting the two corner triangles removes exactly $s(s+1)$ cells, leaving $3s^2-s$. This verifies the claimed dense minimum-degree subsystem.

## An exact positive transfer with lattice height

Let three distinct marks $A,B,R$ lie on a common rotated and translated copy of $Q^{-1}\mathbb Z^2$, where $Q\ge1$ is an integer. Let $c$ be the center of a unit circle through $A,B$. With no further spacing or angle assumption, the following implication holds for that specified center:

$$
\big||R-c|-1\big|<\frac1{120Q^6}
\quad\Longrightarrow\quad |R-c|=1.
$$

Apply a rigid motion to restore the standard lattice. Set $u=B-A$, $v=R-A$, $L=|u|\in(0,2]$, and $T=\det(u,v)$. Let $c'$ be the alternative center, with $c'=c$ at $L=2$, and put $s_c=|R-c|^2-1$. Direct multiplication of the center formulas gives the **branch product**

$$
L^2s_cs_{c'}=F,\qquad
F=L^2|v|^2|v-u|^2-4T^2.
$$

Indeed the two signed residuals are $|v|^2-u\cdot v\ \mathbin{\pm}\ \sqrt{4-L^2}\,T/L$ and $(|v|^2-u\cdot v)^2+T^2=|v|^2|v-u|^2$. All squared lengths lie in $Q^{-2}\mathbb Z$ and $T\in Q^{-2}\mathbb Z$, hence $Q^6 F$ is an integer.

Write $\epsilon=\big||R-c|-1\big|$. For $\epsilon\le1/2$, $|s_c|\le(5/2)\epsilon$, $|c-c'|\le2$, $|R-c'|\le7/2$, and $|s_{c'}|\le12$. Thus $|F|\le120\epsilon$. The stated threshold forces $F=0$.

If $s_c\ne0$, necessarily $s_{c'}=0$, $c\ne c'$, and $T\ne0$ by the branch formula. The two squared residuals differ by $2\sqrt{4-L^2}\,|T|/L$. Here $4-L^2$ is a positive multiple of $Q^{-2}$, so its square root is at least $1/Q$. Also $|T|\ge Q^{-2}$. Using $L\le2$ gives $|s_c|\ge Q^{-3}$, contradicting $|s_c|\le(5/2)\epsilon$. This verifies exact incidence even when the opposite branch happens to contain the third mark.

Consequently the same bound snaps any number of simultaneous three-mark cells with two exact contacts each, preserving the specified original centers and all shared marks. A relative threshold depending only on the number of marks cannot give this guarantee, as the three-support construction shows. For general real marks an analogous uniform argument would need an independent bound for a nonzero algebraic defect, or geometric separation from the degenerate strata in a compact normalized configuration space. The Taylor estimate above gives an upper bound for a defect and yields no such lower bound.

For a reproducible finite check take $m=6$, $h=10^{-9}$, $z=\lfloor 10^{50}/\sqrt2\rfloor/10^{50}$. Use marks $(1+ih+h^3,0)$, $(0,1+jh+h^3)$ and $(w_k,w_k)$ with $w_k=z+kh/2+h^3$. Exact rational evaluation finds $F\ne0$ on every one of the $\binom{23}3=1771$ triples. Independent evaluation of the center formula at 80 decimal digits gives maximum residual $1.76777\cdot10^{-17}$ across the 36 candidate circles. Minimum mark and center spacings are approximately $7.07107\cdot10^{-10}$ and $1.00000\cdot10^{-9}$ respectively. The decimal estimates illustrate the scale. The vanishing tests used exact integer numerators.

## Companion multiplicity in the same construction

The existential perturbation above can also make the second geometric intersections of all $C_{ij}$ with the horizontal axis pairwise distinct. This addition concerns the existential examples for arbitrary $m$ and tolerance, without making any new assertion about the specific 23-point numerical check.

Write $\Phi=(\Phi_x,\Phi_y)$. The second horizontal coordinate is $U(a,b)=2\Phi_x(a,b)-(1+a)$, near $-1$, since the two horizontal roots are symmetric about the center's first coordinate. Shrink the chart so that $\partial_a U$ stays nonzero, using $D\Phi(0,0)=I$. For any fixed $a$, $U$ cannot be constant on any interval in $b$. Otherwise $\Phi_x$ would be fixed and the unit-distance equation for the fixed first contact would allow at most two values of $\Phi_y$. By continuity the center would then be constant while the second contact varied over an interval on its line, an impossibility. For two cells with distinct first indices one can thus vary the first site's coordinate in just one expression. For cells with the same first index and distinct second indices one can vary the second site's coordinate in just one expression. Every forbidden equality $U(a_i,b_j)=U(a_k,b_l)$ is consequently a proper real-analytic zero set in the full open perturbation box. Excluding the finitely many such closed sets leaves a dense open subset. Intersect this subset with the dense open set avoiding all exact triple incidences, and choose rational site coordinates there. The previously established spacing and approximation estimates hold throughout the box.

Thus the $m^2$ distinct actual circles each have one horizontal input site, one exact exterior input site and their own horizontal companion, absent from the input. If $d_u$ counts these circles at companion $u$, then $\sum_u d_u^2=m^2$. The designated second exterior labels retain the stated linear reuse and pair multiplicity, and have distance less than $\eta\Delta$ from their circles. The construction has **no exact second exterior input contact**. It shows that an upper bound on the companion moment and reuse of the labels, even with this geometric approximation, cannot alone rule out quadratically many candidate circles. Here $\Delta$ measures the spacing of input marks and centers; the auxiliary companions may be much closer to each other.
