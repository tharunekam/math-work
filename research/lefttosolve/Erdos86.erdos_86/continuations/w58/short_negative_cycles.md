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

## Many rooted obstructions on disjoint sets of directions

The face and packing bounds also locate cycles at the same vertex. With the choices m,L above, let q_x be the probability, over a uniform m-set S of free directions, that x lies on a retained negative simple cycle of length ≤L inside the face through x with directions S. Then E_x q_x≥ε/2.

Indeed, in each m-face of density p_F delete short negative cycles until none remains. The residual density is at most 1/2+ε/2 by (1). All endpoints of removed edges lie on one of the original cycles. Since a face vertex meets at most m edges, at least a (p_F−1/2−ε/2) fraction of its vertices lie on such a cycle. Average over faces.

For any fixed k and n≥km, sample k disjoint uniform ordered m-sets of directions and one common uniform root x. The probability that every one of the k faces has a qualifying cycle through x is at least
\[
 (\varepsilon/2)^k-\binom{k}{2}m^2/n .
\]
With independent direction sets the conditional probability is q_x^k and Jensen applies. Conditioning on disjointness costs at most the probability of an intersection, at most the displayed union bound. The resulting k cycles meet exactly at x, and use disjoint directions. Both requirements pertain to the same retained graph.

## Whole-row replacement and prices of local negative cycles

Fix r≥3, k≥1 and a cycle length limit L≥6, independent of n. Write b(H) for the probability that all k disjoint rooted r-faces in the preceding experiment contain a retained negative simple cycle of length at most L through their common root. Here r need not equal the m chosen for a lower bound. For any square-free G on Q_n with n≥kr and any 0≤t≤1, there is a random square-free H such that
\[
 \mathbb E[p(H)-1/2]=t(p(G)-1/2),\qquad
 \mathbb E b(H)\le\binom r2^k t^{2k}.
\]

Keep the original edge row in each direction independently with probability t. For this realization order all kept directions first, and use the canonical fully frustrated signing in that order. In the other directions retain exactly the positive edges of the signing, after multiplying each of those directional signs by a uniform independent phase ±1. These phase changes are vertex switchings, so they preserve all cycle products. The expected density of every replaced row is one half. A square with a kept and a replaced direction has opposite signs on the two replaced edges. Among two replaced directions the later row has opposite signs on its two edges. These observations prove square-freeness.

In a face containing at most one kept direction every cycle of H is positive. The replaced edges are all positive in the chosen signing. The sign in the sole kept direction depends only on earlier kept bits, which are fixed in the face, and a closed walk uses that direction an even number of times. A qualifying cycle therefore needs at least two kept directions within its own block. For k disjoint blocks these binomial events are independent; each has probability at most binom(r,2)t². This argument also bounds the probability of any negative cycle anywhere in each block face.

Let p_* be the unrestricted cofinal square-free density. For every fixed λ>0 the cofinal upper limit of max_H [p(H)−λ b(H)] equals 1/2 if and only if p_*=1/2. Balanced positive-edge graphs achieve density at least one half and b=0. A superhalf sequence with limiting surplus δ>0 gives, for each fixed t, an expected priced surplus at least tδ−λ binom(r,2)^k t^{2k}, positive for small t. At sufficiently large prices taking t=(δ/(2kλ binom(r,2)^k))^{1/(2k−1)} gives a lower bound of order λ^{−1/(2k−1)}. More generally a uniform asymptotic inequality p−1/2≤C b^θ+o(1), with θ>1/(2k), would suffice for the root: when necessary replace θ by min(θ,1), then use concavity, the two displayed expectations, and t↓0. The argument supplies a criterion and the rooted obstruction, while the needed upper inequality remains open.

On the explicit Q6 witness, 408 of 1,280 rooted three-face samples contain a negative hexagon through the root. There are 134 successful ordered samples out of 1,280 for complementary triples, occurring at 30 distinct roots. The replacement replay checked all 185,728 graph, mask and phase choices in Q3, including the 23,216 exact averages over phases.
