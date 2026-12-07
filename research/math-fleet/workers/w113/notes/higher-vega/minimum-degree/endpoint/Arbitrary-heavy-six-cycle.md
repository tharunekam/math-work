# An arbitrary heavy six-cycle shell, and balanced blocks of arbitrary internal structure

Let a triangle-free finite weighted graph contain a complete blow-up of a six-cycle on six nonempty sites. Its three opposite pairs are \(P_0,P_1,P_2\), with respective total weights \(m_0,m_1,m_2\). Every outside vertex belongs to one \(O_i\) and sees exactly both sites of \(P_i\) completely and no other shell vertices. Thus each \(O_i\) is independent. Outside pairs may have any triangle-free adjacency compatible with these assumptions. Require weighted degree at least \(1/3\) on the shell sites and put \(p=\sum_i m_i\).

**Heavy-shell theorem.** If \(p\ge1/2\), the graph has a true half of unordered edge mass at most \(399/20000=1/50-1/20000\). There is no balance or biregularity hypothesis on the three outside groups. The theorem applies to any cyclic support having an occupied six-site column of mass at least \(1/2\). It also applies directly to every genuine six-landmark graph with all three outer diagonals absent and \(s\ge1/4\); the six outer classes have mass \(2s\). Indeed the permitted neighbours of a vertex of \(A_i\) then have total mass \(s-t_i+x_i=1/3\), forcing all the permitted off-diagonal and vertical edges. The same calculation applies to \(B_i\). The inner \(X_i\)'s are its three outside groups.

Every graph vertex sees exactly two sites when summing the six weighted shell degrees. Their total is two, and hence all six equal \(1/3\). Subtracting opposite equations, the three opposite differences satisfy \(d_{i-1}+d_{i+1}=0\), extended by \(d_{i+3}=-d_i\). Thus opposite site weights agree. In particular each site in \(P_i\) weighs \(m_i/2\), and
\[
             |O_k|=1/3-(m_i+m_j)/2\qquad(\{i,j,k\}=\{0,1,2\}).
\]

Take any two opposite-pair totals \(x\ge y\) from distinct phases and denote the third index by \(k\). The whole \(x\)-pair together with \(O_k\) is independent of mass \(1/3+(x-y)/2\). If it already supplies a half the cost is zero. Otherwise supplement with the required mass from the \(y\)-pair. This fits whenever \(x+y\ge1/3\). Every supplementary vertex sees exactly \(x/2\) of the base, giving
\[
                        F(x,y)=x(1/3+y-x)/4 .
\]
In particular \(\alpha\ge1/3+(\max m_i-\min m_i)/2\).

Sort \(x\ge y\ge z\). If \(x-z\ge7/50\), then \(\alpha\ge1/3+7/100\) and Razborov's independence bound gives the claimed upper bound (or an independent half for \(\alpha\ge1/2\)). Otherwise \(x-z\le7/50\). If \(x+z<1/3\), then \(x\le(1/3+7/50)/2\), while \(x+y\ge2p/3\ge1/3\). Thus \(F(x,y)\le x/12<399/20000\). For \(x+z\ge1/3\) and \(p\le2/3\), use \(z\le(p-x)/2\), so
\[
       F(x,z)\le x(1/3+p/2-3x/2)/4
               \le(1/3+p/2)^2/24\le1/54.
\]

It remains to treat \(p\ge2/3\). The second construction takes three alternating shell sites and a true half from the normalized outside. The shell contributes zero internal cost and has exactly mass \(p/2\). An outside vertex sees one chosen shell site of mass at most \(x/2\). Razborov's general triangle-free upper \(27/1024\) on the normalized outside gives the upper \(G=(1-p)x/4+(27/1024)(1-p)^2\). At \(p=1\) take the alternating sites alone. Put \(d=x-p/3\). We have \(0\le d\le7/75\) and \(x-z\ge3d/2\). Also \(x+z\ge1/3\) here since \(y\le p/2\). The two feasible bounds to compare are consequently
\[
 \frac{(p/3+d)(1/3-3d/2)}4,\qquad
 \frac{(1-p)(p/3+d)}4+\frac{27(1-p)^2}{1024}.
\]
On a closed rectangle all displayed factors are nonnegative. Replace each by its separate maximum to obtain two rational rectangle bounds and take the smaller. The exact verifier covers \([2/3,1]\times[0,7/75]\) by 366 rectangles, 261 using the phase-pair construction and 105 the alternating construction. The maximum rectangle upper is \(88252133/4423680000<399/20000\). Finite rounding preserves the result, and rational approximation gives the real-weight version of the two external triangle-free inequalities.

## A mass bound for ordered three-coloured blocks

A separate conclusion allows *arbitrary* triangle-free internal graphs. Suppose a graph is composed of linearly ordered blocks. In each block three independent phases have identical total weight \(v\) per phase. Between blocks, earlier phase \(i\) may join later phase \(i+1\) only, with cyclic phases modulo three. If **no block has total weight greater than one half**, then there is a true half of cost at most \(25/1296<1/50\). Neither a minimum degree nor a six-cycle is needed for this conclusion.

Cyclically moving an initial segment of blocks to the end preserves the model after rotating their phase labels by \(+2\bmod3\). Indeed an edge from a moved phase \(i\) to an unmoved phase \(i+1\) is now allowed from \(i+1\) to \(i+2\). Thus a heaviest block can be first. Put \(L=1/6\) and \(u=\max v\le L\). Take a full global phase and fill \(L\) from the next phase in block order, using proportional selection in a partial block. Average over the three phases. For each block the mean of its three bipartite densities is at most \(2/3\), since a phasewise independent random triple spans at most two edges.

If \(u\le3L/5\), the elementary prefix calculation from the [mixed-column theorem](Mixed-phase-balanced-columns.md) gives
\[
 L^2/2+uL/6+u^2/8\le129 L^2/200 <25/1296 .
\]
If \(3L/5\le u\le L\), fully consume the heaviest block and put \(r=L-u\le2u/3\). Its mean internal cost is at most \(2u^2/3\); it sends cost at most \(ur\) to the remaining selection. The remaining mean internal and cross cost is at most \(2ur/3\). To see this last bound, a first partial block costs at most \(2vr/3\) for \(v\le u\). A first full block costs at most \(2v^2/3\), sends at most \(v(r-v)\) to later selected mass, and leaves \(2u(r-v)/3\) by induction. Their sum is at most \(2ur/3\) since \(r\le2u/3\). Combining gives \(5uL/3-u^2\le25L^2/36=25/1296\). This treats arbitrary phase order and arbitrary internal missing-edge patterns.

The block conclusion applies, for example, to cyclic representations whose full columns each have equal phase totals and whose partial runs between them each weigh at most \(1/2\), provided each full column weighs at most \(1/2\). At a balanced full column all three global phase totals at that seam equal \(1/3\), before and after moving over it. The cumulative change to phase \(i\) on a run equals its phase-\(i+1\) mass minus its phase-\(i\) mass. Thus each run has equal phase totals. Group each run into one block and keep each full column as one block. If a full column is heavier, the first theorem in this note applies immediately.

The cited general and large-independent-set estimates are Theorems 3.2 and 3.6 of [Razborov, *More about sparse halves in triangle-free graphs*](https://people.cs.uchicago.edu/~razborov/files/halves.pdf). The scalar calculation is reproducible with `python3 verify_heavy_six_cycle.py`.