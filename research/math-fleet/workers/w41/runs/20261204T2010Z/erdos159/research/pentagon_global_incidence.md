# Global pentagon incidence and induced stars of opposite vertices

Let \(G\) be a finite graph of girth at least five on \(n\) vertices, with independence number \(a\ge2\), minimum degree \(\delta\), and \(E>0\) edges. Let \(C\) count its pentagons. For \(e=uv\), let \(O_e\) be the vertices opposite \(e\) on such a cycle. Each \(w\in O_e\) determines the cycle uniquely: there is just one common neighbor \(\ell(w)\) of \(u,w\), and just one common neighbor \(r(w)\) of \(v,w\), by four-cycle exclusion. In particular
\[
\sum_e |O_e|=5C,\qquad \alpha(G[O_e])\le a-1.
\]
The latter follows by adjoining \(u\) to an independent set in \(O_e\).

## Root-to-edge lower bound

Write \(P_v\) for the number of pentagons at \(v\) and \(M_v=\sum_{j\sim v}(d(j)-1)\) for the order of its second sphere. Edges within this sphere correspond bijectively to pentagons at \(v\), and an independent subset extends by \(v\). The independence-number form of Turán's bound gives
\[
2P_v\ge M_v(M_v/(a-1)-1).
\]
Since \(M_v\ge d(v)(\delta-1)\), for \(\delta\ge1\) one obtains
\[
5C=\sum_v P_v \ge E L,\qquad
L=(\delta-1)\left(\frac{\delta(\delta-1)}{a-1}-1\right).
\]
When \(L>0\), both factors in the local inequality may be bounded from below; when \(L\le0\), the claimed inequality holds trivially.

## A hereditary class with exponent \(5/3\)

For \(k\ge1\) let \(H_k\) have vertices \(u,v\) and three private vertices \(\ell_j,w_j,r_j\) for each \(0\le j\le k\). Give it the edge \(uv\), the paths \(u\ell_jw_jr_jv\) for all \(j\), and the edges \(w_0w_j\) for \(1\le j\le k\). No other edges belong to \(H_k\).

Define \(\tau(G)=\max_e\Delta(G[O_e])\), set to zero if every \(O_e\) is empty. A vertex \(w_0\) in \(O_e\) with \(k\) neighbors \(w_1,\dots,w_k\) there gives an **induced** \(H_k\). The leaves are pairwise nonadjacent by triangle-freeness. Adjacent \(w_0,w_j\) cannot share a left label, as that makes a triangle. Two distinct leaves cannot share a left label, as that makes a four-cycle through \(w_0\). The same reasoning applies on the right. The left and right label sets are disjoint independent sets with no edge between them: an edge from a left to a right label would close a four-cycle through \(uv\). Every \(w_j\) meets only its own left and right label by common-neighbor uniqueness, and it avoids both \(u,v\). These observations exclude every extra edge. Conversely an induced \(H_k\) supplies \(k\) neighbors in \(O_{uv}\) for its center. Thus forbidding induced \(H_k\) is equivalent to \(\tau(G)<k\).

In an induced-\(H_k\)-free graph each \(G[O_e]\) has maximum degree at most \(k-1\) and chromatic number at most \(k\). Consequently \(|O_e|\le k(a-1)\). Set \(x=\delta-1\) and \(b=a-1\). If \(\delta\ge1\) then the root-to-edge lower bound gives
\[
(x+1)x^2\le bx+kb^2.
\]
Neighborhoods are independent, so \(x\le b\) and \(x^3\le(k+1)b^2\). Isolated vertices cause no difficulty. The same minimum-degree bound holds in each induced subgraph, using its own independence number (subgraphs with independence number one have at most two vertices). Greedy coloring by a degeneracy ordering then gives
\[
n\le a\left(2+(k+1)^{1/3}(a-1)^{2/3}\right).
\]
In particular this conclusion permits unbounded total pentagon count. For arbitrary \(G\), take \(k=\tau(G)+1\) and rearrange:
\[
\tau(G)\ \ge\ \frac{\max(0,n/a-2)^3}{(a-1)^2}-2.
\]
Thus \(n\ge c a^p\), \(p>5/3\), forces one edge and a single opposite vertex supporting an induced \(H_k\) for \(k=\Omega_c(a^{3p-5})\) as \(a\) grows. This statement holds without edge criticality or minimum-counterexample assumptions.

## Coverage by critical witnesses

Suppose now that all edges are independence-critical. For \(e=uv\), every maximum independent set of \(G-e\) has the form \(\{u,v\}\cup W_e\) with \(|W_e|=a-1\). Select up to \(s\) such cores per edge. Of the \(5C\) incidences between an edge and a pentagon, at most \(s(a-1)E\) have the opposite vertex in any selected core for that edge, by injectivity of the opposite-vertex map. No other vertex of that pentagon can lie in the core, since it is either an endpoint or adjacent to one. Thus when \(L>0\), at least the following fraction of pentagons miss **every** selected core for all five of their edges:
\[
\max(0,1-5s(a-1)/L).
\]
In a hard family with \(\delta\ge c a^{p-1}\), \(p>5/3\), the exceptional fraction is \(O_c(s a^{5-3p})\). Even an optimally chosen fixed number of cores per edge has vanishing coverage in that range. This does not bound the coverage by all cores taken simultaneously.

The root's transversal observation is consistent with this conclusion. For the spoke \(vi\), the core \(W_{vi}\) avoids \(B_i=N(i)\setminus\{v\}\) and contains at least one member of every other branch \(B_j\) at \(v\), since \(\{i\}\cup W_{vi}\) must dominate \(j\). The omitted branch \(B_i\) is dominated by \(W_{vi}\) since \(\{v\}\cup W_{vi}\) is maximum and no member of \(B_i\) is adjacent to \(v\). A core member beyond the second sphere at \(v\) can dominate at most one member of \(B_i\) by four-cycle exclusion. Hence at least \(|B_i|-\#\text{deep core members}\) vertices of \(B_i\) meet core members of the other branches, and their incident branch edges give that many pentagons through \(vi\). This pointwise bound provides no positive lower bound when \(a-d(v)\) is much larger than the omitted branch.

## Arithmetic limitation of unlabelled counts

There is an explicit feasible scalar array at exponent \(7/4\). For multiples \(s\ge10\) of ten take \(a=s^4,\ n=s^7+1,\ d=2s^3,\ h=16s^2\). Prescribe constant degree \(d\), branch size \(d-1\), and exactly \(h\) matched edges between every pair of branches at every root. A root sees \(\binom d2h\) pentagons, and both endpoints of each edge see precisely \((d-1)h\) pentagons through it; the global edge and root totals agree and give an integer pentagon count. This matches exactly the order of a first violation of \(F(a)=a^{7/4}\), and \(d+1>F(a)-F(a-1)\) by convexity and the tangent bound \(F'(a)=7s^3/4\).

For any \(2\le t\le d\), the union of \(t\) branches has prescribed order \(y=t(d-1)\), edge count \(\binom t2h\), and capacity \(K_t=\min(a-d+t,a-1)\ge a/2\). Its Turán inequality holds since \(t(t-1)h\ge2t^2d^2/a\ge y^2/K_t\). The variance vanishes, \(h\le d-2\), the two- and three-branch inequalities hold directly (\(3(d-1)\le 9K_3/4\)), and \(d^2=o(n)\) leaves room for the two endpoint spheres and their prescribed overlap. At either endpoint one could record a core with one entry per nonomitted branch outside the opposite set, and \(a-d\) deep entries. Both endpoint quotas fit arithmetically, since \(2(d-1)\le a-1\), and there are \(d-1-h\ge1\) nonopposite candidates in each nonomitted branch. These numbers do not give simultaneous independent cores or a graph. They show that the unlabeled branch-sum, degree, edge-sharing, and one-core quota inequalities cannot alone exclude this exponent. Actual adjacency, such as the graph induced on \(O_e\), carries extra constraints.

The checks `pentagon_global_stars_check.py` and `pentagon_global_counts_check.py` use Python's standard library. The first tests the exact adjacency matrix of each extracted \(H_k\) in the finite examples, alongside the incidence lower bound and the cubed order inequality. The second tests all integer \(t\) for \(s=10,20,30\) in the scalar construction. Their respective JSON files contain the results.
