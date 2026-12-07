# The sharp circular coloring bound for a balanced pentagon support

Let \(G\) be a finite triangle-free graph with nonnegative vertex weights totaling one. Assume its positive support is a complete balanced blow-up of a five-cycle, with independent classes \(B_i\) of weight \(1/5\) and complete joins precisely between consecutive classes. Require weighted degree at least \(d\) at **every** vertex, including vertices of weight zero. Put
\[
 1/5<d\le2/5,\qquad k=\left\lfloor\frac1{5d-1}\right\rfloor.
\]
Then \(G\) maps to the circular clique \(K_{5k/(k+1)}\). Moreover, among all such weighted graphs, **both the greatest circular chromatic number and the greatest fractional chromatic number are exactly \(5k/(k+1)\)**. These maxima are attained. The ordinary chromatic maxima follow.

| Weighted minimum degree requirement | Largest ordinary chromatic number |
|---|---:|
| \(3/10<d\le2/5\) | 3 |
| \(6/25<d\le3/10\) | 4 |
| \(1/5<d\le6/25\) | 5 |

Here \(K_{p/q}\) has residues modulo \(p\) as vertices, joined when both directed cyclic distances are at least \(q\). The circular chromatic number is the infimum of the ratios \(p/q\) to which a graph maps. Every such coloring gives a fractional coloring of weight \(p/q\), by using the preimages of the consecutive \(q\)-residue blocks with coefficient \(1/q\).

## The coloring from neighborhood weights

The positive neighbors of a vertex can occupy only nonconsecutive pentagon classes: one neighbor in each of two consecutive classes would complete a triangle. Its weighted degree exceeds \(1/5\), so it sees exactly two classes. Write these as \(B_{i-1},B_{i+1}\), with indices taken modulo five. Put \(\eta=d-1/5\) and \(g(v)=w(N(v)\cap B_{i+1})\). Then \(\eta\le g(v)\le1/5\). Two adjacent vertices at the same index would have disjoint neighborhoods of total weight at least \(2d>2/5\) within the same two classes, which is impossible.

An edge between consecutive indices is unrestricted in the coloring below. Orient every other edge from index \(i\) to \(i+2\). For such an edge \(v\to u\), the neighbor sets in the common class \(B_{i+1}\) are disjoint. Consequently
\[
 g(u)\ \ge\ d-w(N(u)\cap B_{i+1})\ \ge\ g(v)+\eta.
\]
The rank \(h(v)=\lfloor g(v)/\eta\rfloor\) lies in \(\{1,\ldots,k\}\) and increases strictly on every edge so oriented. Give \(v\) the residue \(2ki+k-h(v)\pmod{5k}\). For adjacent indices the two directed distances are at least \(2k-(k-1)=k+1\). For an edge from \(i\) to \(i+2\), the shorter-direction displacement before taking residues is \(k+h(u)-h(v)\), between \(k+1\) and \(2k-1\). This is the required homomorphism.

In particular, degrees strictly greater than \(3/10\) give a homomorphism to \(C_5\). At \(d=3/10\) the target is \(K_{10/3}\), and the same upper bound holds on the whole interval \(4/15<d\le3/10\). The next target is \(K_{15/4}\) for \(1/4<d\le4/15\).

## A triangle-free lift preserving independence ratio

For any fixed finite simple graph \(H\) with \(p\) vertices and independence number \(q\), there is a triangle-free graph \(T\), with \(N\) vertices over each label of \(H\), such that \(T\to H\) and \(\alpha(T)=qN\). Here \(N\) may be chosen sufficiently large. The argument uses independent random edges and ordinary counting.

Take independent vertex sets \(V_i\) of size \(N\). For each edge \(ij\in E(H)\), insert every potential \(V_i,V_j\) edge independently with probability \(\rho=N^{-9/10}\). Choose a fixed \(\epsilon>0\) with \(p\epsilon<1\) and \((p+1)\epsilon<1/2\). With probability tending to one, all of the following properties hold.

1. Distinct triangles share no vertex. The expected number of triangle pairs sharing exactly one vertex is \(O_H(N^5\rho^6)=O_H(N^{-2/5})\). Pairs sharing an edge have expectation \(O_H(N^4\rho^5)=O_H(N^{-1/2})\). Markov's inequality suffices.
2. For adjacent parts, any two subsets each of size at least \(\epsilon N\) have more than \(N\) edges between them. Their expected count is at least \(\epsilon^2N^2\rho\). A binomial lower-tail bound gives failure probability at most \(\exp[-c_\epsilon N^{11/10}]\) for each pair of subsets. There are at most \(4^N\) choices per pair of parts.
3. For adjacent parts \(V_j,V_i\), every nonempty \(X\subset V_j\) with \(x=|X|\le\epsilon N\) has more than \((p+1)x\) neighbors in \(V_i\). Otherwise its neighbors lie in a specified set of size \((p+1)x\). A union bound over \(X\) and that set gives at most
\[
 \sum_{x=1}^{\lfloor\epsilon N\rfloor}
 N^{(p+2)x}\exp[-\rho xN/2]=o(1).
\]
The fixed number of choices of the ordered pair of parts causes no change in the limit.

Remove one edge from each triangle. As the triangles were vertex-disjoint, at most one edge incident with any vertex is removed. Each pair of large subsets in property 2 still has an edge, since a matching between those parts has at most \(N\) edges. Each \(X\) from property 3 still has at least \(px\) neighbors in the other part. Call the resulting graph \(T\).

Let \(S\) be independent in \(T\). Its heavy labels, defined by \(|S\cap V_i|\ge\epsilon N\), form an independent set \(I\) in \(H\). If \(|I|\le q-1\), then \(|S|<(q-1)N+p\epsilon N<qN\). If \(|I|=q\), every outside label has a neighbor in \(I\) because a maximum independent set is maximal. Assign each outside label to one such neighbor. For each heavy part \(V_i\), the largest outside portion assigned to it, of size \(x\), forces at least \(px\) vertices missing from \(S\cap V_i\). This covers the total size of all portions assigned to \(i\), including the case where they are empty. Summing gives \(|S|\le qN\). Conversely the union of all \(q\) parts over a maximum independent set of \(H\) has size \(qN\). This proves the lift assertion.

## Realizing every step

Use \(H=K_{p/q}\), \(p=5k,\ q=k+1\). It has independence number \(q\). Indeed, translate a member of an independent set to zero and represent all members by integers between \(-(q-1)\) and \(q-1\). Since \(p\ge3q-2\), a span of at least \(q\) makes both directed distances between its endpoints at least \(q\). The span is therefore at most \(q-1\). Any \(q\) consecutive residues attain this bound.

In each positive class take \(k\) atoms of weight \(1/(5k)\). The \(5k\) labels of \(H\) are precisely the pairs \((i,h)\), \(1\le h\le k\), under the residue formula above. Give the vertices of \(T\) weight zero. A vertex of \(T\) over \((i,h)\) sees the first \(h\) atoms of \(B_{i+1}\) and the last \(k+1-h\) atoms of \(B_{i-1}\). It has weighted degree \(d_k=(k+1)/(5k)\ge d\). The positive vertices have weighted degree \(2/5\).

For pairs of labels at indices \(i,i+2\), \(H\) has an edge exactly when the second rank is larger. Their prefix and suffix in the shared positive class are disjoint. Labels at consecutive indices have disjoint pairs of positive classes. Thus every edge of \(T\) joins vertices with disjoint positive neighborhoods. The graph formed by adjoining \(T\) to the balanced positive pentagon is triangle-free.

The uniform fractional-clique dual assigning \(1/(qN)\) to each vertex of \(T\) has value \(p/q\), as its independent sets have size at most \(qN\). Thus the full graph has fractional chromatic number at least \(p/q\). Its circular coloring constructed above gives the opposite inequality for both chromatic parameters. Taking ceilings gives the ordinary maxima in the table. If one requires the minimum degree to equal \(d\) exactly, split a positive atom into twins as needed, and add a new zero-weight vertex seeing all of one class and mass \(d-1/5\) in a nonconsecutive class. Its degree is \(d\), all previous degrees persist, and the previous extremal graph still embeds by selecting one representative from each split atom.

## A concrete sharp example on twenty vertices

For the 65-edge graph in **Sharp-three-tenths.md**, take both positive vertices at index \(i\) to residue \(4i\), its left ghost to \(4i+1\), and its right ghost to \(4i\), modulo ten. This is a \((10,3)\)-coloring. The exact verifier excludes a \((13,4)\)-coloring, visiting 234,858 partial assignments after fixing the first residue to zero by rotation. It checks all original adjacencies when propagating the remaining target domains.

To see why this one excluded target proves sharpness, fix a cyclic order of \(n\) source vertices and write their real coordinates as \(x_1\le\cdots\le x_n\) on a circle of circumference \(r\). Order, wraparound and the two unit separations required by each edge are all difference constraints \(x_v-x_u\ge a-br\) with \(a,b\in\{0,1\}\). Feasibility is equivalent to every constraint cycle having nonpositive total weight. Necessity follows by summation. Conversely, longest paths from an added zero-source give feasible potentials whenever there is no positive cycle, since cycles of nonpositive weight can be removed. The least feasible \(r\) for this order is therefore \(\max A/B\) over its simple cycles with \(B>0\), where \(A=\sum a\le n\), \(B=\sum b\). Zero-denominator constraints already hold for a feasible order. At a rational optimum \(p/q\), scaling the differences by \(q\) gives integer longest-path potentials and therefore an actual \((p,q)\)-coloring. Taking the minimum over the finitely many orders proves that an optimum in lowest terms has numerator at most \(n\).

With \(n=20\), the greatest ratio in \([3,10/3)\) of numerator at most twenty is \(13/4\). Ratios of at most \(13/4\) map to that target by sending residue \(j\bmod p\) to \(\lfloor13j/p\rfloor\bmod13\): every arc of length at least \(q\) advances by at least \(\lfloor13q/p\rfloor\ge4\), in both directions on an edge. The excluded target thus gives \(\chi_c=10/3\). Every proper blow-up of the twenty-vertex graph is homomorphically equivalent to it and has the same circular chromatic number.

**verify_circular_threshold.py** checks the concrete upper coloring, the exhaustive lower-target obstruction, the finite numerator calculation, and all rank-pair and disjointness identities for the first 24 circular clique templates. Its input is the previously registered **sharp-ghosts.json**. The adjoining **GhostReflection.lean** and its original compiler return independently prove triangle-freeness and sharp ordinary four-chromaticity with no axioms. The all-\(k\) result follows from the rank and lift arguments above.
