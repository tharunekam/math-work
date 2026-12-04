# Convex order, exact contacts and first-order contacts

Research check, 2026-12-04. I found no verified published \(o(n^2)\) upper bound for distinct three-rich unit circles on vertices in strictly convex position, or under the hypothesis of no three collinear points. In the 1975 paper Erdős's separately posed general-position variant requires both no three collinear and no four cocircular. The Pach–Pinchasi convex-position theorem counts equilateral triangles of a prescribed side length. Equal circumradius allows varying triangle shape and orientation. [Erdős, 1975, p. 2](https://www.renyi.hu/~p_erdos/1975-41.pdf) and [Pach–Pinchasi, Theorem 1](https://math.nyu.edu/~pach/publications/triangles.pdf).

Elekes's lower bound of order \(n^{3/2}\) permits no three collinear, by a generic choice in the published construction. Choose generic unit vectors \(u_1,\ldots,u_m\), and take the \(\binom m2\) pair sums. The \(\binom m3\) triple sums are distinct unit-circle centers. To check collinearity of three different pair sums, view their index pairs as three graph edges. If they form a triangle then their sums are three translated negatives of distinct unit vectors. Otherwise the graph has a leaf. Vary its unit vector with all others fixed and the corresponding sum runs on a circle, which cannot lie in the line through the other two distinct sums. Each bad triple excludes only a proper algebraic set. The star of sums sharing one index is cocircular, so this observation does not transfer the lower bound to Erdős's stronger general-position variant. [Erdős's account of Elekes's proof, §III](https://www.renyi.hu/~p_erdos/1983-15.pdf).

## Exact cyclic-word obstruction

Take the vertices \(v_i\) of a regular \(N\)-gon of circumradius one and prescribe any partition into disjoint triples, in any cyclic order. For each triple choose its own distinct translation vector of norm less than \((1-\cos(2\pi/N))/3\), and translate its vertices together. Its three contacts stay on a unit circle centered at that translation. At every intermediate stage the functional \(p\mapsto v_i\cdot p\) uniquely exposes the vertex with index \(i\), since the original margin is \(1-\cos(2\pi/N)\) and translations reduce it by less than twice the norm bound. Thus strict convexity and the prescribed cyclic order survive. In particular two distinct rich circles may alternate around all six vertices. A forbidden cyclic word consisting entirely of disjoint triples cannot yield the desired estimate.

A four-vertex restriction does hold. If three triples among four vertices determine three distinct unit circles, translate the center of the first one to zero and call its vertices \(a,b,c\). Relabel so that the other two triples share \(a,b\) and \(a,c\) respectively with the first. The other two centers are \(a+b\) and \(a+c\). Their circles meet at \(a\) and \(a+b+c\), forcing the fourth point to be the orthocenter of the first triangle. Four distinct points in an orthocentric system cannot be strictly convex: the acute triangle in the system contains the fourth point. This restriction permits quadratic abstract examples. For instance the nonzero vectors of \(\mathbb F_2^d\) with edges \(\{x,y,x+y\}\) have \(n(n-1)/6\) triples and each pair lies in only one edge.

## A quadratic first-order construction

Take the \(4m-1\) real projective lines obtained from \(x=i,\ y=j,\ x+y=k\) with \(1\le i,j\le m\) and \(2\le k\le 2m\). They have \(m^2\) distinct grid triple points. Use a new affine chart whose infinity line misses every pairwise intersection. The transformed lines are pairwise nonparallel and all the grid triple points remain finite. Write each line as \(v_i\cdot x=h_i\) with unit normal \(v_i\). The distinct \(v_i\) are strictly convex points. For each grid triple point \(c_e\), set

\[
p_i(t)=(1+t h_i)v_i,\qquad C_e(t)=t c_e.
\]

The points \(p_i(t)\) remain strictly convex for sufficiently small \(|t|\). For every prescribed incidence \(i\in e\), the identity \(v_i\cdot c_e=h_i\) gives exactly

\[
\|p_i(t)-C_e(t)\|^2=1+t^2\|h_i v_i-c_e\|^2.
\]

The \(m^2\) center velocities are different. This supplies quadratic multiplicity for the linearized unit-contact equations. The residual term prevents any claim of exact unit circles for \(t\ne0\).

For an exact deformation through second order, allow every tangential velocity. Let \(J\) be a quarter-turn, write \(p_i(t)=v_i+t(h_i v_i+k_iJv_i)+t^2 q_i+o(t^2)\) and \(C_e(t)=tc_e+t^2 d_e+o(t^2)\). Define \(s_{ei}=Jv_i\cdot c_e\) when \(i\in e\). Equating the quadratic coefficient of squared distance to zero gives the simultaneous necessary conditions

\[
v_i\cdot d_e = v_i\cdot q_i + \tfrac12(s_{ei}-k_i)^2 \qquad (i\in e).
\]

For a fixed first-order arrangement this is a linear feasibility test after setting \(A_i=v_i\cdot q_i+k_i^2/2\). Each equation becomes \(v_i\cdot d_e=A_i-k_i s_{ei}+s_{ei}^2/2\). Passing the test would establish compatibility only through second order.

## An exact failed second-order test on a 5 by 5 grid

Use \(0\le i,j\le4\), \(k=i+j\), \(D_{ij}=9+i+2j\), and take the chart \((x,y)\mapsto (x,y)/(9+x+2y)\). Its infinity line avoids intersections of the 19 original lines, including the three original points at infinity. The grid center velocities are \(c_{ij}=(i,j)/D_{ij}\). The transformed vertical, horizontal and diagonal lines have respective unnormalized normals

\[
N_{V_i}=(9+i,2i),\qquad N_{H_j}=(j,9+2j),\qquad N_{D_k}=(9+k,9+2k).
\]

At every grid point \(N_{V_i}+N_{H_j}=N_{D_k}\). Write \(L=\|N\|\), \(u=JN\cdot c_{ij}\) and take \(v=N/L\) for each line. Multiplying its second-order equation by \(L\) gives

\[
N\cdot d_{ij}=L A-k_{\rm line}u+u^2/(2L).
\]

Add the vertical and horizontal equations and subtract the diagonal equation. This eliminates \(d_{ij}\). Next set \(b_{ij}=[X^iY^j](X-1)^2(Y-1)^2(X-Y)^2\), multiply this combined equation by \(w_{ij}=D_{ij}b_{ij}\), and sum over the grid. On every row, column and diagonal the coefficients \(b_{ij}\) have zero sum and zero first moment. For the diagonals this follows by substituting \(X=Y=t\) in both the polynomial and its \(X\)-derivative. The quantities \(D_{ij}\) and \(D_{ij}u=JN\cdot(i,j)\) are affine along each grid line. Thus the weighted sum cancels every free \(A\) and \(k_{\rm line}\).

The remaining forcing sum is nonzero. On \(V_4\) the entries of \(b_{4j}\) are \((1,-2,1,0,0)\), \(L=\sqrt{233}\) and \(u=(13j-32)/(13+2j)=13/2-233/(2D_{4j})\). The coefficient of \(1/\sqrt{233}\) in the forcing sum is

\[
\tfrac{233^2}{8}\left(\tfrac1{13}-\tfrac2{15}+\tfrac1{17}\right)=\tfrac{233^2}{3315}\ne0.
\]

The squared normal lengths of the other lines are

\[
(81,104,137,180),\quad (81,122,173,234,305),\quad (162,221,290,369,458,557,666,785,914).
\]

None is divisible by the prime \(233\). The multiquadratic field generated by their square roots therefore excludes \(\sqrt{233}\), so their forcing terms cannot cancel the displayed term. The second-order equations are inconsistent for these first-order velocities, even with all tangential velocities and all center accelerations free. Reversing any chosen normal changes only the sign of that line's forcing and leaves the argument valid. The nonzero finite weighted sum also persists under sufficiently small changes of the affine chart denominator. This excludes a family of prescribed deformations and makes no assertion about other first-order velocities or arbitrary convex configurations.
