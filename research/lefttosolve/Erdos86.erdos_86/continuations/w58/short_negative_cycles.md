# Short negative cycles forced by density above one half

Give the edge from x to x⊕e_i the sign σ_i(x)=(-1)^{Σ_{j<i}x_j}. Every coordinate square has negative sign product. A cycle is negative when the product of these fixed signs around it is −1. Switching signs at vertices preserves cycle signs. On a coordinate face the fixed outside bits contribute a constant sign in each free direction, which is removed by a linear vertex switching. Reordering the axes also preserves cycle signs. The ratio of the two signings is positive on every square and hence on every closed walk, by exchanging adjacent directions and cancelling immediate backtracks.

**Finite theorem.** Let H be any subgraph of Q_n of edge density p. Suppose all its negative cycles have length greater than L, where L≥1. For every 1≤m≤n,
\[
 p\le\frac12+\frac1{2\sqrt m}
           +\left(\frac{(m+2)\log 2}{L}\right)^2. \tag{1}
\]
Thus the cofinal maximum density of graphs omitting all negative cycles of length at most L tends to one half with upper error O(L^{−2/5}). Take m of order L^{4/5}. The lower limit follows by taking the positive edges of a switching with at least half the host edges positive. A random switching has mean density one half, and the resulting subgraph has no negative cycle of any length.

**Consequence for the unrestricted problem.** For 0<ε≤1/2 put m=ceil(4/ε²) and L=ceil(2(m+2)log(2)/√ε). If n≥m and p≥1/2+ε, at least an ε/(1−ε) fraction of the m-dimensional coordinate faces contain a negative cycle of length ≤L=O(ε^{−5/2}). Furthermore H has at least ε n2^{n−1}/(2L) pairwise edge-disjoint such cycles, each supported on at most m directions. In a square-free graph all these cycles have length at least six. All their edges are retained.

## Vector assignments on the signed double cover

It suffices to prove (1) in an m-dimensional face and average. Form the double cover of its retained signed graph. A lift (x,b), with b=±1, is joined to (y,bσ_xy) across each retained edge. Write s̄ for the other lift of s and d for graph distance, with d=∞ for disconnected pairs. A walk from s to s̄ projects to a negative closed walk. Splitting a closed walk at repeated vertices shows that every negative closed walk contains a negative simple cycle of no greater length. Thus d(s,s̄)>L for every s.

Put a=(m+2)log(2)/L. On the set of the 2^{m+1} lifts define the real vector u_s(z)=exp(−a d(s,z)), with exp(−∞)=0, and v_s=u_s/‖u_s‖. The norm in the denominator is at least one. The distance triangle inequality gives
\[
 \langle v_s,v_{\bar s}\rangle\le 2^{m+1} e^{-aL}=\frac12 .
\]
Consequently the unit vector w_s=(v_s−v_s̄)/‖v_s−v_s̄‖ is defined and w_s̄=−w_s.

For adjacent lifts s,t the corresponding entries of u_s,u_t differ by a factor between e^{−a} and e^a on their common support. Pointwise this implies u_s²+u_t²≤2 cosh(a)u_s u_t. Summing and using the arithmetic-geometric mean inequality gives ⟨v_s,v_t⟩≥sech(a). Let ρ=max_s ⟨v_s,v_s̄⟩≤1/2. Both v_s−v_s̄ and v_t−v_t̄ have norm at least √(2(1−ρ)). For nonzero vectors h,k,
\[
 \left\|h/\|h\|−k/\|k\|\right\|^2\le\|h-k\|^2/(\|h\|\|k\|).
\]
Apply this to the two differences. The triangle inequality, together with the same adjacent-lift estimate for the twins, gives
\[
 1-\langle w_s,w_t\rangle
 \le\frac{2(1-\operatorname{sech}a)}{1-\rho}\le 2a^2 .
\]
The last inequality follows by integrating sech(t)tanh(t)≤t on [0,a]. In particular, assigning W_x=w_(x,+) gives σ_xy ⟨W_x,W_y⟩≥1−2a² on every retained edge. The bound holds simultaneously on all those edges.

## Host spectral estimate and packing

The symmetric signed adjacency matrix U of the full m-cube satisfies U²=mI. Its diagonal entries after squaring count the incident directions. The two paths between vertices at distance two have opposite signs, and all other off-diagonal entries vanish. For any assignment of unit Euclidean vectors W_x, apply the operator bound ‖U‖≤√m separately in every vector coordinate and sum. The average of σ_xy⟨W_x,W_y⟩ over all host edges is at most 1/√m. This uses the usual spectral calculation for the fully frustrated hypercube. Wang studies the scalar switching optimum for the entire host. [Wang, The frustration index of fully frustrated hypercubes](https://arxiv.org/abs/2611.14906)

Every missing edge contributes at least −1 and every retained edge contributes at least 1−2a². Hence p(1−2a²)−(1−p)≤1/√m. Using p≤1 proves (1).

With the displayed choices of m and L, every face with no such negative cycle has density at most 1/2+ε/2. Other faces have density at most one. Averaging forces the claimed fraction. For the packing, repeatedly delete all edges of an available negative cycle of length ≤L lying in an m-face until none remains. The final density is at most 1/2+ε/2. At least (ε/2)n2^{n−1} edges were removed and each cycle accounted for at most L.

The replay in short_negative_cycles.js checks all spanning subgraphs through Q3. It compares the signed-cover shortest path with exact switching minimization and checks the vector angle estimates by integer arithmetic. Of the 2,902 square-free Q3 graphs, 2,832 are balanced, 64 have a shortest negative cycle of length six, and six have one of length eight. The 113-edge acyclic Q6 witness admits ten edge-disjoint negative hexagons in the tested greedy packing. The unrestricted conjecture would require a further bound controlling these obstructions for near-maximizers.
