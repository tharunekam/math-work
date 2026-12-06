# A translation obstruction for unit-contact components

Fix a finite number of labels and a feasible diameter budget $D$. Maximize the number of exact unit pairs among the placements with all distinct-label distances in $[1,D]$. Such a maximizer exists because the achievable counts form a nonempty finite set of integers. At the globally minimal diameter, this chooses a representative among the true diameter optimizers. Indeed a feasible placement with attained minimum distance greater than one could be scaled down to beat the optimum. The following conclusions hold for every unit-count-maximizing representative. An arbitrary optimizer at the same cardinality can have isolated sites.

Let $C$ be a nonempty proper union of connected components of the exact unit graph, and put $U=A\setminus C$. Then for **every** $x\in C$ and $y\in U$, there are $z\in C$ and $w\in U$ such that
$$
  |z+(y-x)-w|>D .
$$

Otherwise translate all of $C$ continuously from its initial position to $C+y-x$. At the start and at the endpoint all cross distances are at most $D$, so convexity of the closed disk makes this true throughout the motion. Initially all cross distances are greater than one, while at the endpoint $x$ collides with $y$. At the first new unit contact, all sites are separated and have diameter at most $D$, and every old unit contact remains fixed in length. This contradicts maximality. The variable diameter pairs need not persist during the motion.

For a finite nonempty $B$ define $r(B)=\min_{x\in B}\max_{z\in B}|z-x|$. Choosing minimizing sites on both sides and applying the triangle inequality gives
$$
  D<r(C)+r(U).
$$
In particular $C$ cannot be a singleton. The Lean module proves both inequalities.

## Diameter of every unit component

The Lean theorem component_span_of_cover gives the following deduction from explicit geometric hypotheses. Suppose $A\subseteq\overline B(o,R)$ with $R<D$ and every point of the diameter hull $\bigcap_{p\in A}\overline B(p,D)$ is within distance strictly less than $\rho$ of some site of $A$, where $\rho>0$. Then every nonempty proper union $C$ of unit components satisfies
$$
 \operatorname{diam} C > D-R-3\rho .
$$

Write $\delta=\operatorname{diam} C$ and $r=\min_{y\in U}|y-o|$. Choose a site $y\in U$ attaining $r$, so $r(U)\le R+r$. If $r\le\rho$, the radius inequality and $r(C)\le\delta$ prove the claim. Suppose $r>\rho$. Since $o$ belongs to the diameter hull, there is a site $x$ within $\rho$ of $o$, and it must belong to $C$.

Put $s=\min(r-\rho,D-R)$. For each $z\in C$, take the point $z'$ at distance $s$ from $o$ on the ray opposite $z$. For $z=o$ choose any ray. The triangle inequality puts $z'$ in the diameter hull. Its covering site $c$ satisfies $|c-o|<s+\rho\le r$, hence $c\in C$. The distance from $z$ to $c$ is greater than $|z-o|+s-\rho$, so $|z-o|<\delta-s+\rho$. The chosen central site $x$ thus has eccentricity in $C$ below $\delta-s+2\rho$. If $s=r-\rho$, combining this with $r(U)\le R+r$ gives the stated conclusion. If $s=D-R<r-\rho$, covering two opposite points at distance $s$ from $o$ produces two sites in $C$ at distance greater than $2s-2\rho$, which also suffices.

For actual global diameter optimizers, Mingyu Jeong's Theorem 3 gives an enclosing disk with $R=D/2+O(\sqrt D)$, and Proposition 4.7 gives the diameter-hull covering estimate $\rho=8\sqrt D+1$ for $n\ge3$. Applied to the unit-count-maximizing representative, the preceding argument gives $\operatorname{diam} C\ge D/2-O(\sqrt D)$ for **every** exact unit component. The single-component case has diameter $D$ immediately. Because each connected component joins its farthest sites by unit edges, it also has at least $\operatorname{diam} C+1$ sites. This deduction uses the preprint's stated geometric estimates. It imposes no lattice or triangle assumption and does not force the components to coincide. [Jeong, Theorem 3 and Proposition 4.7](https://hexagonmath.org/pdf/2612.00324v1)

## Geometric inputs from classical inequalities

An independent derivation supplies explicit constants for all sufficiently large diameters. The enclosure and covering estimates below hold for every global optimizer. Maximizing the unit count enters only in the final application to a component. This derivation is in written mathematics.

Let $K=\operatorname{conv}(A)$ have perimeter $P$, area $B$, and inradius $r$, and let $o$ be an incenter. The perimeter bound $P\le\pi D$ follows by integrating the widths of $K$ in Cauchy's perimeter formula. The disk lattice comparison gives $n-1\ge \pi D^2/(2\sqrt3)$. Indeed a uniformly translated triangular lattice of minimum distance one has expected count $2\pi t^2/\sqrt3$ in a disk of radius $t<D/2$. Any placement of that disk containing $n$ sites gives a smaller-diameter competitor after restriction to $n$ sites and normalization of the minimum distance. Take $t\uparrow D/2$.

Oler's inequality gives $B\ge(\sqrt3/2)(n-P/2-1)\ge\pi D^2/4-\sqrt3\pi D/4$. If $R_c$ is the circumradius of $K$, the Bonnesen inequality gives $\pi^2(R_c-r)^2\le P^2-4\pi B\le\sqrt3\pi^2 D$. Since $R_c\ge D/2$, this yields
$$
r\ge D/2-3^{1/4}\sqrt D.
$$
[Oler's packing inequality, Folkman and Graham](https://doi.org/10.4153/CMB-1969-096-7) · [Bonnesen's inequality, Klain, equation (6)](https://faculty.uml.edu/dklain/Klain-Isoperimetric.pdf#page=10)

If $z$ belongs to the diameter hull, the closed $D$-ball around $z$ contains $A$, hence $K$. Testing the point of the inball opposite $z$ about $o$ yields $|z-o|\le D-r$. In particular $A$ lies in this disk of radius $R=D-r$.

Set $L=\lceil\sqrt{\pi D}\rceil$ and $a=1+(L-1)/\sqrt2$. For all sufficiently large $D$, the inradius bound gives $r>a$. Every $z'$ with $|z'-o|\le r-a$ lies within distance strictly less than $a$ of a site. To see this, suppose all sites are at least $a$ away, and center an $L\times L$ unit square grid at $z'$. Its extreme sites have distance $a-1$ from $z'$. Thus the grid is one-separated from every old site and lies in the closed $(r-1)$-ball around $o$, inside the interior of $K$.

Every endpoint of a diameter pair is a vertex of $K$, by strict convexity of a Euclidean ball about the opposite endpoint. Consecutive hull vertices are at least one apart, so the number $h$ of diameter endpoints is at most $P\le\pi D\le L^2$. Delete these endpoints and add the grid. Retained old sites have all their mutual distances strictly below $D$. Any pair with an interior grid site also has distance strictly below $D$, since the closed $D$-ball about its other site contains $K$. Trimming to $n$ points and scaling by the reciprocal of their attained minimum distance gives an exact-minimum-one competitor of diameter strictly below $D$.

Radially project any diameter-hull point onto the closed $(r-a)$-ball around $o$. The projection moves it by at most $D-2r+a$, and the projected point lies strictly within $a$ of a site. This gives a strict cover with $\rho=D-2r+2a$. Substitution into the Lean span inequality shows that every component of a unit-count-maximizing representative has diameter greater than
$$
\frac D2-\bigl(7\,3^{1/4}+6\sqrt{\pi/2}\bigr)\sqrt D-6
$$
for all sufficiently large $D$. For the connected case its diameter is $D$ directly. The grid exchange proves the inputs independently of Jeong's numerical estimates. Radial projection and local cavity insertion also occur in his proof of Theorem 10. [Jeong, Section 4.4](https://hexagonmath.org/pdf/2612.00324v1#page=25)

# First-contact matchings in a triangle-free diameter optimizer

Let $n\ge2$ and let $A=(a_i)_{i=1}^n$ be a labeled planar configuration with minimum distance one and globally minimal diameter $D$ among all $n$-point configurations with minimum distance one. Suppose the exact unit graph of $A$ contains no triangle. There exists a triangle-free optimizer $P=(p_i)$ with the same diameter for which
$$
p_j-p_i=a_j-a_i\qquad\text{whenever }|a_j-a_i|=1
$$
and the following translation obstruction holds. For each nonempty proper union $S$ of components of the unit graph of $P$, each $u\in S$, and each $w\notin S$, there exist $i\in S$ and $j\notin S$ with
$$
 |p_i+(p_w-p_u)-p_j|>D .
$$
Consequently $D<r(P_S)+r(P_{S^c})$, where $r(B)=\min_{x\in B}\max_{y\in B}|x-y|$ for finite nonempty $B$.

Choose $P$ to maximize the number of unit edges among the triangle-free labeled optimizers satisfying all the displayed vector constraints. The class contains $A$, and its set of achievable edge counts is finite, so a maximum is attained. Fix $S,u,w$ and put $t_0=p_w-p_u\ne0$. For each ordered crossing pair $(i,j)\in S\times S^c$ put $d_{ij}=p_j-p_i$. Under translation of $S$ by $t$, its distance is $|t-d_{ij}|$. At $t=0$ every crossing distance exceeds one. Suppose all crossing distances at $t_0$ were at most $D$.

The translations $0,t_0$ then belong to every closed upper-constraint disk $\overline B(d_{ij},D)$. Strict convexity puts every $s t_0$, $0<s<1$, in their common interior. Choose $s$ sufficiently close to one that $|s t_0-d_{uw}|<1$. Finiteness gives an open neighborhood $V$ of $s t_0$ on which all upper bounds are strict and this crossing distance remains below one.

Consider the unit circles with centers among the **distinct** vectors $d_{ij}$. Two such circles intersect in at most two points. None contains $0$, since initially every crossing distance exceeds one. The rays from $0$ through all pairwise intersection points form a finite union of rays with empty planar interior. Choose $t\in V$ outside it. Along the segment $[0,t]$ the upper bounds hold by convexity. At its first crossing-unit contact all crossing distances are at least one and every newly touching pair has the same center $d_{ij}$. Indeed a point of two circles with distinct centers would be an avoided intersection.

The crossing edges created at this time are a matching. If two of them shared the endpoint $i$, equality of their centers would give $p_j=p_{j'}$, hence $j=j'$ by separation. The same reasoning applies at the other endpoint. The internal graphs of $S$ and $S^c$ have retained all their edge vectors. Any triangle meeting both sets requires two crossing edges sharing a vertex, so the first-contact configuration is still triangle-free. It has minimum distance one, diameter at most $D$, and at least one more unit edge. Global optimality forces its diameter to equal $D$. All the original prescribed edge vectors persist, because their endpoints were joined in the unit graph of $P$ and therefore moved together. The gain contradicts the choice of $P$.

For the radius inequality choose anchors $u,w$ that attain the two site-centered radii. Every translated crossing distance is at most $|p_i-p_u|+|p_w-p_j|\le r(P_S)+r(P_{S^c})$. The strict translation obstruction gives the conclusion.

This written argument applies when a single triangle-free global optimizer is given, even if other optimizers at the same cardinality have triangles. It gives a triangle-free representative to which the geometric deductions from the translation obstruction apply while preserving all originally prescribed unit-edge vectors. The eventual Erdős conclusion still requires excluding such representatives for all sufficiently large $n$.
