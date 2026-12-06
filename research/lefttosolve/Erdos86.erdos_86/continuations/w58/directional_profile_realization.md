# Exact directional counts from mixtures of odd cube signings

There are \(N=2^{n-1}\) geometric edges in each direction of \(Q_n\). A retained graph has count \(c_i\) and signed bias \(b_i=2c_i/N-1\) in direction \(i\). Say that a graph is **odd on squares** when each geometric square contains one or three retained edges. Let \(O_n\) be the convex hull in \(\mathbb R^n\) of the bias vectors of all such graphs. A covered square-free graph permits one, two or three retained edges on every square.

**Finite realization.** There is an absolute \(C\) such that for all sufficiently large \(n\), integer counts \(c_i\) with
\[
 b+\frac{C\log n}{n}B_2^n\subseteq O_n
\]
occur in a single covered square-free graph. If every \(c_i\) has the same parity the graph can be odd on every square. For arbitrary parities it is obtained by adding at most \(n\) edges to an odd-square graph. The common-parity condition for an odd-square graph is necessary when \(n\ge3\).

A second sufficient condition uses the smaller body
\[
 Z_n=\{\,\mathbb E[\epsilon\,g(\epsilon)]:g:\{-1,1\}^n\to[-1,1]\,\}, \tag{1}
\]
with independent fair signs. The same conclusions hold when \(b+C n^7/\sqrt N\, B_2^n\subseteq Z_n\). This includes every integer profile with \(\|b\|_2\le1/\sqrt2-Cn^7/\sqrt N\). The radius \(1/\sqrt2\) is sharp as the radius of an origin-centered Euclidean ball inside the convex hull of covered square-free profiles for every \(n\ge2\). This is a statement about profile space. Input graphs can already satisfy further necessary inequalities.

### Signs and the profile bodies

Use \(+1\) for a retained edge. Fix the signing \(\sigma_i(x)=(-1)^{\sum_{j<i}x_j}\). All square products are \(-1\). Every such signing has the form \(\sigma_{uv}\xi_u\xi_v\) for vertex signs \(\xi\). Indeed the quotient by \(\sigma\) has product one on every square. Its product along a coordinate path from the origin depends only on the endpoint, since adjacent coordinate flips can be interchanged and equal consecutive flips can be cancelled. The resulting products define the desired signs. Multiplying the products of the \(2^{n-2}\) disjoint \(ij\)-squares gives the product of all signs in the two directions. This is \(+1\) when \(n\ge3\), forcing \(c_i,c_j\) to have equal parity.

At a uniform vertex the two incident signs for distinct directions \(i,j\) have mean product zero in an odd-square graph. On a square the sum over its four corners of the two-sign products factors as the product of the sums in the two parallel pairs, and one of these sums is zero. Each direction has sign second moment one. Applying the orthogonal projection bound to the constant function gives \(\sum b_i^2\le1\). Thus \(O_n\subseteq B_2^n\).

Give the even vertices independent fair signs. At an odd vertex \(y\), the vector \(s=(\sigma_{y,y+i}\xi_{y+i})_i\) consists of independent fair signs. Choose the odd sign independently conditional on the even signs with mean \(g(s)\). Each physical edge in direction \(i\) then has mean sign \(\mathbb E[\epsilon_i g(\epsilon)]\). This proves \(Z_n\subseteq O_n\). The support function of (1) at \(a\) is \(\mathbb E|\sum a_i\epsilon_i|\), by choosing the sign of the sum for \(g\). The sharp first-moment Khintchine inequality gives \(2^{-1/2}B_2^n\subseteq Z_n\). Conversely a covered square-free graph has \(b_i+b_j\le1\) for each pair, by averaging the upper bound of three retained edges per square. This supplies the matching universal radius. The Khintchine constant is Szarek's \(p=1\) theorem. [Reference](https://mathworld.wolfram.com/KhintchineInequality.html)

### Local adjustments for integer counts

Reserve an even number \(M\) of odd vertices for each of \(n+1\) vectors
\[
 v^0=\mathbf1,\qquad v^i=\mathbf1-2e_i\quad(1\le i\le n).
\]
The selected centers have disjoint even-neighbor sets. At a center \(y\) of type \(j\), fix its even neighbor signs so that \((\sigma_{y,y+i}\xi_{y+i})_i=v^j\). In each type start exactly half the center signs positive and half negative. Changing the number of positive centers of this type by \(a\) changes the directional **counts** by \(a v^j\), for every integer \(|a|\le M/2\). The odd centers have disjoint incident edge sets, so these changes add exactly.

For the parity adjustment, also reserve an edge in every direction. Require all these edges to be absent and both transverse edges of every incident square touching its two endpoints to be absent. This is achieved by setting signs at the endpoints and their immediate neighbors: set the central edge negative, then independently select each of the two neighboring vertex signs in every transverse direction to make the two transverse edges negative. The remaining parallel edge is positive by the odd-square law. Thus adding the reserved edge changes every incident square from one edge to two. Choose the closed endpoint neighborhoods disjoint, with all star vertices outside them. Greedy choice works for the two values of \(M\) used below: selecting a center forbids at most \(O(n^2)\) other odd centers, since only distance at most two interferes, and the \(n\) extra edge neighborhoods forbid \(O(n^3)\) centers. It suffices that \(n^3 M=o(N)\). The number of forced even or odd signs in total is \(O(n^2 M+n^2)\).

For a common-parity target take \(c'=c\). In the other case decrease each odd \(c_i\) by one so that the entries of \(c'\) are even. Its bias \(b'\) differs from \(b\) by at most \(2\sqrt n/N\) in Euclidean norm. Suppose an initial randomly constructed odd-square signing, respecting the reservations, has expected counts exactly \(c'\), and there is an outcome with
\[
 \|\Delta\|_\infty=\|c'-c(\mathrm{initial})\|_\infty\le M/(8n).
\]
The components of \(\Delta\) have a common parity \(s\in\{0,1\}\). Take \(a_i=(s-\Delta_i)/2\) and \(a_0=s-\sum_{i=1}^n a_i\). Then \(\sum_{j=0}^n a_j v^j=\Delta\); all \(|a_j|\le M/2\) for large \(M/n\). Flip the required numbers of centers to get \(c'\) exactly. Each remaining odd target discrepancy is a single positive correction using the corresponding reserved edge. No square meets two reserved edges, and every changed square has exactly two retained edges.

### Realizing the larger hull

Partition the coordinates into 64 blocks of sizes differing by at most one. Within each block form as many disjoint groups of \(\ell=\lceil3\log_2 n\rceil\) coordinates as fit, ignoring leftover bits. Each group represents an \(\ell\)-bit word. Label the block by the index whose word is largest, with a fixed tie order. Label the vertex by all 64 block indices. If the block has \(T\) groups, a specified group wins with probability at most \(1/T+(T-1)2^{-\ell}\le2/T\): with a uniform tie rule symmetry gives probability \(1/T\), and a change under the fixed tie rule requires a tie with this group. Flipping a particular coordinate can change the winner only if its group wins before or after the flip, so every per-axis boundary fraction is \(O(\log n/n)\). The maximum uniform mass of any partition cell is at most \((O(\log n/n))^{64}\le n^{-30}\) for large \(n\).

Take \(M=2\lfloor N/(2n^5)\rfloor\). For any \(z\in O_n\), draw an odd-square template from a finite mixture of profile mean \(z\), and translate it uniformly. Each physical edge in direction \(i\) has mean sign \(z_i\). Independently in every partition cell sample such a template, choose a vertex gauge representing its translated signing relative to \(\sigma\), and multiply the whole cell's gauge by an additional independent fair sign. Use those vertex signs inside the cell. Override all previously reserved vertex signs by their prescribed values. All squares still have odd retained size, including squares crossing cell boundaries.

An edge with free endpoints in one cell has mean \(z_i\). An edge with one fixed endpoint or with free endpoints in different cells has mean zero. An edge with both endpoints fixed has deterministic sign. Hence the attainable mean bias vectors include the convex set \(D O_n+u\), where \(D\) is diagonal and \(D_i\) counts the fraction of \(i\)-edges of the first type. The bounds above give
\[
 0\le 1-D_i\le O(\log n/n)+O(n^2M/N),\qquad
 \|u\|_2\le O(n^{5/2}M/N).
\]
Since \(O_n\subseteq B_2^n\), every member of \(O_n\) moves by \(O(\log n/n)\) under this affine map. In every unit direction its support function therefore loses at most that amount. The stated interior margin (enlarging the absolute \(C\)) implies \(b'\in D O_n+u\) by finite-dimensional separation. Use a mixture giving exactly that expectation.

The independent variables are the sampled gauges, translations and common signs for each cell, treated as one draw per cell. Changing a cell can change \(c_i\) by at most its number of vertices. The sum of squared cell sizes is at most \((2N)^2 n^{-30}\). Bounded differences places all \(n\) counts within \(M/(8n)\) of their expectations with positive probability; the failure probability is at most \(2n\exp[-\Omega(n^{18})]\). The integer corrections complete the proof.

### Exponential margin for the Rademacher body

Instead take \(M=2\lceil 50 n^3\sqrt N\rceil\) and use the independent even vertex construction for (1). Override reserved even signs by their fixed values. At every unreserved odd vertex sample the sign with conditional mean \(g(s)\) from its actual even neighbors; use the prescribed starting sign at a reserved odd vertex. The mean profile is an affine function of the table \(g\). It differs coordinatewise from \(\mathbb E[\epsilon g(\epsilon)]\) by at most \(O(n^3M/N)\). Only a reserved odd endpoint or an odd endpoint having a reserved even neighbor can change that edge's expectation. The image of the cube of tables is convex, and in every unit direction its support loss relative to (1) is at most \(O(n^{7/2}M/N)=O(n^{13/2}/\sqrt N)\). The exponential margin in the theorem covers this loss and the parity correction. Thus some table gives the exact initial means \(c'\).

Changing one even sign can affect at most \(n+1\) counted edges in a fixed direction. An independent uniform variable used for an odd sign affects at most one. Bounded differences now places all counts within \(M/(8n)\) of their means, with failure probability \(2n\exp[-\Omega(M^2/(n^4N))]\). Use the same exact corrections.

### Consequence for physical exchanges

If an arbitrary source graph has one of the stated profiles, translate the source and the single covered target by every even translation. They have identical edge multiplicities at each host edge, since the even translation group acts freely and transitively on the \(N\) geometric edges of any fixed direction. Reassign the occupied copies edge by edge. Each of the \(N\) children has *exactly* the source count in every direction and has zero vacancy. There is no condition on the algebraic degree of the source rows. At exactly half density with all source directions balanced, the separate parity construction achieves the same conclusions with \(O(n^3)\) translations.

### Exact dyadic mixtures after adding coordinates

For a complementary finite statement choose \(2^m\) covered square-free graphs \(G_z\) on \(Q_k\), with \(k\ge1,\ m\ge1\). On \(Q_{k+m}\) use \(G_z\) within the layer \(z\). Set every new directional row equal to full transverse parity. Every square meeting a new direction then contains exactly one edge from that parallel pair. This realizes the precise average of the old profiles, with every new direction exactly balanced. There is no restriction on the distance of the average from the boundary.

If all inputs are odd-square, all output squares can also be odd by using just one more balanced direction. Write the gauge of \(G_z\) relative to the \(k\)-dimensional prefix signing as \(\eta_z(x)\). On the full \(Q_{k+m+1}\), with coordinates ordered \(x,z,w\), switch the prefix signing by the single vertex sign
\[
 \xi(x,z,w)=\eta_z(x)(-1)^{w\sum_j z_j}.
\]
The original \(x\)-rows remain precisely those of \(G_z\). Each \(z\)-row switches sign between the two values of \(w\) and is balanced. The \(w\)-edge has sign \((-1)^{\sum_i x_i}\), so it too is balanced. Every square has negative sign product. Thus the added coordinates allow exact dyadic mixture realization even on boundary faces where the same-dimensional interior theorem makes no assertion.

### Polynomially many translated copies with exact profiles in every child

For the \(C\log n/n\) interior condition in the first theorem the \(N\) copies in the physical exchange can be reduced to \(q=O(n^9)\). Only translations of the input are needed. Every child is covered, is square-free, and has the exact input count in every direction. In every child the proportion of squares with exactly two retained edges is \(O(n^{-4})\). The polynomial exponent here is an upper bound.

The following random sets supply independently adjustable edges. In a slot mark each of the \(nN\) cube edges independently with probability \(n^{-4}\). Keep a marked edge only if its closed endpoint neighborhood is disjoint from that of every other marked edge. One edge conflicts with \(O(n^3)\) possible others. Its retention probability \(f\) is the same at all physical edges, with \(f\sim n^{-4}\). Write \(F_{si}\) for the resulting set in slot \(s\), direction \(i\). Its expected size is \(fN\). Two independent slots have expected intersection \(f^2 N\) in a fixed direction. Changing one original mark alters \(O(n^3)\) retained indicators, so bounded differences gives, with failure probability \(\exp[-N/\mathrm{poly}(n)]\), simultaneous relative error at most \(1/10\) in these means for polynomially many slots, pairs and directions. In each slot condition on all its row sizes being in this range (or resample that slot). This costs a factor \(1+o(1)\) in the intersection failure bound. The common single-edge marginal \(f'\) after conditioning is \(f+O(\exp[-N/\mathrm{poly}(n)])\), by symmetry and the rejection probability.

For each slot and direction put \(t_{si}=\lfloor |F_{si}|/2\rfloor\). Prescribe all these edges to be absent, with their neighborhoods set as in the single protected edge construction. The total number of fixed vertex signs is \(O(n^2 fN)\). The extra bias norm cost is \(O(n^{5/2}f)=O(n^{-3/2})\), and their neighborhoods together forbid at most \(O(n^3 fN)=o(N)\) adjustment centers. The preceding \(O_n\) proof therefore gives a covered base graph with these edges absent and with exact row counts \(c_i-t_{si}\): the target bias shift has norm \(O(\sqrt n f)\). Any further reserved parity-correction edge can be chosen disjoint from the free neighborhoods and the other correction edges by the same greedy bound (among edges of a specified direction at most \(O(n^2)\) conflict per previous edge). The bases and all of their arbitrary modifications on the free edges are covered and square-free. They differ from an odd-square graph on at most \(n+\sum_i|F_{si}|\) edges.

Translate each slot's base and its free sets by one independent uniform translation. The free sets still have their original independent laws. Independently choose \(q=\lceil C_0 n/f^2\rceil\) uniform translates of the source. For one direction, let \(d_e=\#\{s:e\in F_{si}\}\) and let \(D_e\) be the desired input multiplicity minus the base multiplicity at \(e\). For all edges simultaneously, with positive probability,
\[
 0.9qf\le d_e\le1.1qf,\qquad |D_e/d_e-1/2|\le1/100.                   \tag{2}
\]
Indeed the per-slot mean of the free indicator is \(f'\). The expected source occupancy is \(c_i/N\), the expected base occupancy is \((c_i-Et_{si})/N\), and \(|Et_{si}/N-f'/2|\le1/N\). Apply Hoeffding across the independent slots both to the free counts and to \(D_e-d_e/2\), using a sufficiently large absolute \(C_0\), and union bound over all host edges. The intersection and row-size estimates also hold on this outcome. The row total identity \(\sum_e D_e=\sum_s t_{si}\) in direction \(i\) holds exactly, regardless of the translations. 

Within this direction seek a zero-one assignment on incidences \(e\in F_{si}\) with column sums \(D_e\) and slot sums \(t_{si}\). Start with \(x_{se}=D_e/d_e\). Let \(a_s=t_{si}-\sum_{e\in F_{si}}x_{se}\), so \(\sum_s a_s=0\) and \(|a_s|\le 1+0.011fN\). For every two different slots \(s,r\), transfer \((a_s-a_r)/q\) from \(r\) to \(s\), spread equally over the edges of \(F_{si}\cap F_{ri}\); do this once per unordered pair, allowing a negative transfer. Column sums do not change and the slot sum change for \(s\) is exactly \(a_s\). Each incidence changes in absolute value by at most
\[
 \frac{(1.1qf)\,2(1+0.011fN)}{q\,(0.9f^2 N)}<1/10
\]
for large \(n\). Together with (2) this gives a feasible fractional flow with capacities one. Integral bipartite flow gives the required zero-one assignment. Use the assignments in all directions. The number of squares touched by the exceptional edges of each child is at most \((n-1)(n+1.1nfN)\); dividing by \(n(n-1)N/4\) proves the two-edge fraction assertion. This completes the exact physical exchange and the per-child directional claim.

The accompanying replay checks all \(Q_2,Q_3\) gauge signings, supports of the two profile bodies for explicit weights, the integer correction formula, the winner boundary count, cubical realization of each parity correction, and the fractional-to-integral slot repair on an overlapping finite incidence system.
