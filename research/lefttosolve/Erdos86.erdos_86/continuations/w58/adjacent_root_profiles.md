# Neighbor degrees at the endpoints of a retained cube edge

Let \(H\) be a spanning subgraph of \(Q_n\) with no complete square. An isometry takes a specified retained edge to \(x=0\), \(y=e_0\). Write \(m=n-1\) and index the transverse axes by a set \(I\) of size \(m\). Prescribe \(P,Q\subseteq I\), the transverse directions retained at \(x,y\), respectively. Prescribe integers \(1\le u_i\le n\) for \(i\in P\) and \(1\le v_i\le n\) for \(i\in Q\), to be the degrees at \(x+e_i,y+e_i\). The two root degrees are already fixed as \(1+|P|\) and \(1+|Q|\).

## The labelled criterion

A square-free \(H\) realizes these data if and only if
\[
\begin{aligned}
 \sum_{i\in S}\bigl(n-u_i-\mathbf1_{i\in Q}\bigr)&\ge\binom{|S|}{2}
       &&\text{for all } S\subseteq P,\\
 \sum_{i\in T}\bigl(n-v_i-\mathbf1_{i\in P}\bigr)&\ge\binom{|T|}{2}
       &&\text{for all } T\subseteq Q.
\end{aligned}
\]
For each \(i\in P\cap Q\), the direction-zero edge between \(x+e_i\) and \(y+e_i\) must be absent. Each singleton inequality allocates the required omission at its endpoint. In the \(x\) layer an unordered pair \(i,j\in S\) requires a further omission at \(x+e_i\) or \(x+e_j\), directed toward \(x+e_i+e_j\). These candidate edges are distinct for distinct pairs. Subtract the forced vertical omissions and count all pairs to obtain the first inequality. The \(y\) calculation gives the second.

Conversely, form a bipartite matching problem in the \(x\) layer. The left vertices are pairs from \(P\). Give label \(i\in P\) exactly \(n-u_i-\mathbf1_{i\in Q}\) slots, each adjacent to all pairs containing \(i\). For any family of pairs whose union is \(S\), it has at most \(\binom{|S|}2\) members and their collective neighborhood has the displayed number of slots. Hall's theorem matches every pair. Omit the outward edge toward the doubleton at the matched endpoint of each pair. Do the same in the other layer and omit every forced direction-zero edge. At each prescribed neighbor, omit enough additional edges to leave the specified degree, keeping its root edge. Its \(n-1\) outward edges suffice because the target is at least one and the assigned omissions fit its capacity. Outward horizontal edges from distinct singleton endpoints are distinct. A vertical edge common to two prescribed neighbors has already been fixed absent. Every other optional vertical edge affects at most one prescribed neighbor, so these choices are compatible.

Complete the graph by omitting all edges outside the root edge and those incident with the prescribed neighbors or roots. In either layer, a square at the root has an absent root edge or an assigned omission. Every other horizontal square reaches transverse Hamming weight at least three and has an absent edge there. A mixed square based at the transverse origin has an absent root-side edge or a forced vertical omission. Every other mixed square has an absent vertical edge at transverse weight at least two. This proves sufficiency on the actual cube, for every \(n\ge1\).

For \(Q_3\), take \(P=Q=\{i\}\), \(u_i=3\), \(v_i=1\). At the individual roots the neighbor-degree lists \((2,3)\) and \((2,1)\) each satisfy the single-root subset criteria. The common vertical edge must be absent, contradicting \(u_i=3\). There is no example in \(Q_1\). In \(Q_2\) there is one transverse label. If both sides retain it, the two root degrees are two, and each individual root criterion already forces the other prescribed degree to be one. If the label is absent from one side there is no shared omission to impose.

## Degrees given without relative axis labels

Let \((u_i)_{i\in P}\) and \((v_i)_{i\in Q}\) now be lists of lengths \(p,q\le m\) awaiting separate assignments to the same \(m\) axes. For one list of length \(p\) set \(c_i=n-u_i\). If any \(S\subseteq P\) violates \(\sum_{i\in S}c_i\ge\binom{|S|}2\), set \(\rho_P=-1\). Otherwise set
\[
 \rho_P=\min_{S\subseteq P}\left(p-|S|+\sum_{i\in S}c_i-\binom{|S|}2\right).
\]
Define \(\rho_Q\) in the same way. All attainable numbers of shared axes form the integer interval
\[
 \max(0,p+q-m)\ \le r\ \le\min(\rho_P,\rho_Q).
\]
These quantities can be computed by sorting each list of capacities and testing the prefixes.

For the proof, take the matching problem with \(c_i\) slots and every pair mandatory. Add one optional left item per label \(i\), eligible only for its slots. For any left item family with labels in \(S\), its cardinality is at most \(\binom{|S|}2+|S|\); its neighborhood consists of all slots at the labels that occur. Taking all internal pairs and all optional singletons in \(S\) realizes the bound with that neighborhood. The maximum matching therefore leaves exactly \(\max_S(\binom{|S|}2+|S|-\sum_{i\in S}c_i)\) left items unmatched, by the deficiency form of Hall's theorem. Start with a matching saturating the mandatory pairs and augment until maximum. Every augmenting path preserves saturation of all previously matched left vertices. Thus at most \(\rho_P\) optional items, and every cardinality up to \(\rho_P\), can be covered alongside the mandatory pairs. Their labels can pay a forced common-rung omission. Choose \(r\) such labels on each side, identify them bijectively and assign the remaining \(p-r\) and \(q-r\) labels disjointly. This is possible exactly when \(p+q-r\le m\). The labelled criterion then applies.

In particular the two individual single-root criteria are sufficient when relative labels are free. On the \(x\) side the distinguished partner has degree \(1+q\) and capacity \(m-q\). The individual inequalities excluding that partner are the transverse pair tests. Including the partner adds the conditions
\[
 \sum_{i\in S}c_i+(m-q)\ge\binom{|S|+1}{2},
\]
equivalent to \(\rho_P\ge p+q-m\) once transverse feasibility holds. The same argument applies on the \(y\) side. Thus the interval is nonempty precisely when both individual criteria hold.

## Sharp uniform degree throughout the closed neighborhood

For every \(n\ge1\) there exists a square-free \(Q_n\) subgraph whose minimum degree on the entire geometric closed neighborhood of a specified retained edge is
\[
 D=\left\lfloor\frac{2n+1}{3}\right\rfloor.
\]
All degrees on that neighborhood can equal \(D\). Conversely, if a vertex and every one of its retained neighbors have degree at least \(D'\ge1\), the individual root criterion applied to \(D'\) retained neighbors gives \(D'(n-D')\ge\binom{D'}2\). Thus \(D'\le D\).

For sharpness set \(p=q=D-1\) and prescribe all listed degrees to be \(D\). Both individual criteria hold by \(n-D\ge(D-1)/2\). Choose feasible labels by the unlabelled criterion. With constant target degrees we may choose any two label sets of those sizes with the minimum intersection. Fix every singleton rung outside the intersection present. For \(D\ge2\), a retained neighbor with a present rung has \(n-2\) remaining, horizontal slots in which to place \(n-D\) omissions. When its rung is forced absent, use the remaining \(n-D-1\) omissions on those horizontal slots. The same pair matching fits in either case. At every singleton where the root edge is absent, the rung is present and \(D-1\) of the \(n-2\) outward horizontal edges can independently be retained. None of these edges is required to break a square at its root. Delete all higher rungs and all edges from transverse weight two to three or higher. This realizes degree \(D\) at both roots and at all their host neighbors. For \(n=1,2\), the full matching in the distinguished axis gives \(D=1\).

## Finite replay

Run `node adjacent_root_profiles.js`. The script enumerates both horizontal layers and all possible vertical choices at singleton transverse sites, with the distinguished edge retained and all higher vertical edges absent. It enumerates horizontal edges between singleton and doubleton sites even when the singleton's edge to its root is absent. Edges at higher transverse levels can be discarded without changing any specified degree. For every distinct feasible labelled target it reconstructs an actual \(Q_n\) graph, checks every square and reads back the root and neighbor degrees. For every pair of degree multisets it checks every candidate overlap count and the separate single-root criteria.

| Dimension | Normalized graphs | Labelled targets | Feasible targets | Separate passes excluded by shared labels | Unlabelled multiset pairs | Overlap counts tested |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 7 | 9 | 6 | 0 | 9 | 13 |
| 3 | 713 | 256 | 104 | 18 | 100 | 217 |
| 4 | 1,072,025 | 15,625 | 4,151 | 1,428 | 1,225 | 3,681 |

A separate part of the replay constructs a uniform-degree graph in every dimension from 1 through 12, verifies every square and checks all \(2n\) vertices in the specified closed neighborhood.

These are counts for the distinguished edge and the stated finite search space. This result concerns adjacent-root degree data. Its proof and replay impose no degrees beyond the prescribed neighborhoods. No Lean verification of this theorem is claimed.

## An arbitrary prescribed cube face

The same construction separates the couplings around an entire prescribed face. Decompose $Q_n=Q_k\times Q_m$, where $m=n-k\ge1$. Let $H_0$ prescribe all edges in the core $Q_k\times\{0\}$. For each core vertex $x$ specify its retained transverse directions $R_x\subseteq[m]$. Prescribe a degree $h_{xi}$ at every first-layer vertex $(x,\{i\})$; these include the vertices whose rung to the core is missing. Less data can be prescribed by allowing unspecified degrees as existential choices.

**Exact extension criterion.** The data extend to a square-free graph if and only if $H_0$ is square-free and there are square-free graphs $G_i$ on $Q_k$ satisfying all the following conditions.

1. If $xy\in H_0$ and $i\in R_x\cap R_y$, then $xy\notin G_i$.
2. For each $x,i$, the number
   $$
   u_{xi}=h_{xi}-\mathbf 1_{i\in R_x}-\deg_{G_i}(x)
   $$
   is an integer in $[0,m-1]$.
3. For every $x$ and $T\subseteq R_x$,
   $$
   \sum_{i\in T}(m-1-u_{xi})\ge\binom{|T|}{2}.
   $$

In any extension, take $G_i$ to be the horizontal graph in transverse layer $\{i\}$. The first condition excludes the full square above a core edge in direction $i$. The second counts the remaining outgoing edges at $(x,\{i\})$, towards transverse pairs. The last condition follows by charging each pair in $T$ to a missing edge on its far side.

Conversely, place the chosen core graph, all singleton-layer graphs and the prescribed rungs. At each $x$, apply the single-root pair-to-slot matching to the labels in $R_x$, with capacities $m-1-u_{xi}$. Complete every selected leaf's outward choices to give it exactly $u_{xi}$ such edges. A leaf at a label outside $R_x$ may choose any $u_{xi}$ of its $m-1$ outward edges. No edge in this step is shared by different core sites or by two singleton-layer leaves. Delete all horizontal edges in transverse layers of weight at least two, and all transverse edges between layers of weights two and three or higher. Faces in a horizontal layer are safe by construction. A mixed square out of the core is safe by condition 1; any higher mixed square lacks its horizontal side at transverse weight at least two. A wholly transverse face based at transverse weight zero is protected by the matching or an absent rung; every higher transverse face has a missing edge at layer three or above. This verifies all faces and all specified degrees.

**An exact local obstruction at density $2/3$.** For $m\ge2$ let $D=\lfloor(2m+1)/3\rfloor$. Take any square-free core $H_0$ of maximum degree at most $D$. There is a square-free graph on $Q_{k+m}$ in which the induced core equals $H_0$ and **every vertex of its geometric closed one-neighborhood has degree exactly $D$**. Set all $G_i$ empty and choose $|R_x|=D-\deg_{H_0}(x)$. Prescribe $h_{xi}=D$ at all first-layer sites. A retained leaf has missing capacity $m-D$, and $2(m-D)\ge D-1\ge |R_x|-1$, so all pair inequalities follow. An unretained leaf can choose its $D\le m-1$ outward edges freely.

For a single vertex ($k=0$) this attains the greatest possible minimum degree on its entire geometric closed one-neighborhood: the single-root inequality applied to $D$ retained neighbors of degrees at least $D$ requires $\binom D2\le D(n-D)$. Thus the sharp maximum is $\lfloor(2n+1)/3\rfloor$, with $n=0,1$ immediate. More generally, if $k=o(n)$ then the prescribed-face construction attains degree $(2/3-o(1))n$ throughout this neighborhood, regardless of the square-free graph specified on the core. This controls a small part of the host cube, and does not construct a graph with global density $2/3$.

The shared `neighbor_degree_profiles.js` replay builds 4,698 examples of the prescribed-face construction and checks all 2,388,547 host faces and the degrees of all 171,593 designated vertices. It includes every square-free three-dimensional core with four transverse directions. The adjacent-edge profile enumeration above is independent. Both are finite integer checks.
