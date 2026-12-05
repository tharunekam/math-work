# A sharp bound on a five-dimensional family of weights on the two nine-vertex obstructions

Let \(m(w)\) minimize unordered selected edge weight over all real halves. On the dense template 2037 let \(H\) be its unique degree-four vertex, \(N\) its four independent neighbors, and \(T\) its four other vertices. For **every** normalized nonnegative \(w\) for which all four \(T\)-capacities are equal, with arbitrary \(H\) and arbitrary \(N\)-capacities,
\[
 m(w)\le 3/160 .
\]
Equality holds at the single weighting with \(w_H=1/10\), each \(w_N=1/10\), and each \(w_T=1/8\). For arbitrary original weights,
\[
 m(w)\le 3/160+\frac14\sum_{j\in T}|w_j-\overline w_T|.
\]
Thus \(m(w)<1/50\) whenever this four-coordinate deviation is less than \(1/200\). These assertions also give upper bounds for template 2041. On its compact equal-\(T\) stratum the maximum is strictly less than \(3/160\).

## Literal geometry

Use the physical order \(0,2,4,5,6,7,8,9,10\) on 2037, with local indices zero through eight. Then \(H=1\), the two matching pairs of \(T\) are \(P=(3,8)\) and \(Q=(5,6)\), and the four neighbors are \(N_{00}=4,N_{01}=0,N_{10}=2,N_{11}=7\). Each \(N_{ij}\) joins precisely \(H,P_i,Q_j\). The edges within \(T\) are \(P_0P_1\) and \(Q_0Q_1\). There are fourteen original edges. Swapping endpoints within either pair and interchanging \(P,Q\) gives the eight square symmetries on \(N\).

In the same positions, the physical vertex order for 2041 is \(0,3,4,5,6,7,8,9,10\). It removes just the edge between local vertices 1 and 2. The dense template is isomorphic to the entire orbit-\(A\)-deleted face of the original Vega13 graph. The images in dense-source order are \(1,4,2,5,10,9,8,7,6\), so its symmetric capacities give original orbit coordinates \((0,\mu,h,b)\).

## A cost comparison for a two-by-two additive table

Take an arbitrary half selector at the symmetrized capacities which keep \(H,T\) fixed and replace all four \(N\)-capacities by their mean \(\mu\). Fix its selected \(H\) amount and the four selected \(T\) amounts. Its mass \(r\) on \(N\) has an \(H\) contribution depending only on \(r\). Its four remaining unit costs at \(N\) form the additive table \(p_i+q_j\), where \(p_i,q_j\) are the selected \(T\) amounts. In sorted order these four prices have consecutive gaps \(\alpha,\beta,\alpha\), with a cheapest and dearest cell opposite, and middle cells adjacent to the cheapest. This remains true with ties.

Use the square symmetry on the four equally capped \(T\) vertices to make the largest actual \(N\)-capacity \(a\) cheapest. Put the larger of its two adjacent capacities \(b\) second, the remaining adjacent capacity \(c\) third, and the opposite \(d\) last. Set \(W=a+b+c+d=4\mu\). Then \(a\ge\mu\), \(a\ge d\), \(b\ge c\), and \(a+b\ge W/2\). Fill the required \(r\) greedily in that price order.

Write \((x)_+=\max(0,x)\). Above the common cost of buying \(r\) at the lowest price, the greedy cost is
\[
 \alpha\big[(r-a)_++(r-W+d)_+\big]+\beta(r-a-b)_+ .
\]
Because \(W-d\ge a\), the quantity in brackets is
\[
 \max(0,r-a,2r-W-a+d)\le\max(0,r-\mu,2r-4\mu)
 =(r-\mu)_+ +(r-3\mu)_+.
\]
Also \((r-a-b)_+\le(r-2\mu)_+\). These two inequalities bound the greedy cost by its counterpart with all four capacities \(\mu\), for every real selection mass \(0\le r\le W\). The \(H\) contribution and the two selected \(T\)-matching products are preserved. This constructs a feasible original half at no greater cost than the symmetrized half.

The complete original invariant bound and its equality-set description in `../../invariant-weights/Invariant-weight-optimum.md` now apply to the averaged donor. Its equality line intersects the original face with first orbit coordinate zero only at \((0,1/10,1/10,1/8)\).

## Equality and the strict neighborhood

At those candidate group totals suppose an \(N\)-capacity exceeds \(1/10\). Take one endpoint of each \(T\)-matching edge at capacity \(1/8\), select zero at \(H\), and greedily place \(r=1/4\) on \(N\). The additive prices are \(0,1/8,1/8,1/4\). With the largest \(N\)-capacity \(a\) cheapest and \(d\) opposite, the energy is exactly
\[
 \frac18\max(0,1/4-a,1/10-a+d).
\]
Since \(a>1/10\) and \(d\le a\), this is strictly below \(3/160\). At the unique symmetric center the original dense minimum equals \(30/1600\), also obtained independently by enumerating the nine-vertex half policies. At that same point a selector on 2041 has energy \(18/1600\). Therefore the thinner template has no equal-\(T\) maximizer at value \(3/160\). Its feasible-weight simplex is compact and its minimum-energy value is continuous by the usual half-transfer bound.

For general \(T\)-weights, take a half at their mean while retaining the actual \(H\) and all four actual \(N\)-weights. The usual original-graph clip-and-fill bound raises unordered energy by at most one quarter of the capacity \(\ell^1\) distance. This gives the displayed tubular bound in terms only of \(T\). A supporting graph homomorphism transfers it verbatim to the original vertex capacities whenever their class sums meet this condition.

Run `node verify_nine_grid_alignment.mjs` to reproduce the literal graph isomorphism and edge deletion, all eight automorphisms, 75,120 quarter-integral hinge checks, 1,296 additive price tables, 1,201 exact original donor/physical-selector comparisons, and the two center objectives. The all-weight bounds on the stated stratum follow from the displayed inequalities; the finite checks are separate corroboration. Arbitrary nine-vertex weights beyond the stated bound remain unresolved by this argument.
