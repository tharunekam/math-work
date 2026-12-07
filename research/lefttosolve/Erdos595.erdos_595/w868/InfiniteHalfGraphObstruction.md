# Every Erdős 595 witness contains an induced infinite half-graph

**Written theorem in ZFC; not a Lean result.** Let \(G=(V,E)\) be an undirected loopless graph of arbitrary cardinality. If \(G\) contains neither a countably infinite clique nor an actual infinite half-graph cross pattern, its edges have a countable cover by graphs that are bipartite or homomorphic to a two-coordinate shift graph. In particular, if a \(K_4\)-free graph cannot be covered by countably many triangle-free subgraphs, it contains an **induced copy of the countably infinite half-graph**: there are pairwise distinct \(a_i,b_i\), \(i<\omega\), such that both sides are independent and \(E(a_i,b_j)\) holds exactly when \(i<j\).

The half-graph is in the given graph, not merely in an elementary extension. We assume no uniform finite bound on the lengths of finite ladders. Thus the theorem covers the case of unbounded finite ladder lengths but no actual infinite ladder. It gives a necessary condition on a witness to the registered problem; the half-graph itself is bipartite and is not such a witness.

## 1. From the absence of an infinite cross pattern to a compact adjacency kernel

Regard \(E\) as a symmetric \(\{0,1\}\)-valued function. For an ultrafilter \(U\) on \(V\) and a Boolean function \(f\), write \(\lim_U f\) for the unique value whose fibre belongs to \(U\). We claim that under the no-cross-pattern hypothesis all double limits commute:
\[
\lim_{a\to U}\lim_{b\to W} E(a,b)
=
\lim_{b\to W}\lim_{a\to U} E(a,b).
\]
If they differ, use symmetry to swap \(U,W\) if necessary so the left one is 1 and the right one 0. The set \(A=\{a:\{b:E(a,b)=1\}\in W\}\) then lies in \(U\) and the set \(B=\{b:\{a:E(a,b)=0\}\in U\}\) lies in \(W\). Neither ultrafilter is principal, since evaluation at one fixed point commutes with the other limit. Recursively first choose \(b_i\in B\) adjacent to every \(a_j\) for \(j<i\), intersecting finitely many members of \(W\). Then choose \(a_i\in A\) nonadjacent to every \(b_j\) for \(j\le i\), intersecting finitely many members of \(U\). Remove all previously chosen points, including the current \(b_i\) when choosing \(a_i\); the ultrafilters are free. This gives the forbidden strict cross pattern on two disjoint sequences. No compactness passage from arbitrarily large finite patterns is being made.

Let \(p_x=E(x,-)\), and let \(K\) be the closure of the realized rows \(p_x\) in the product \(\{0,1\}^V\). The map \(\pi:\beta V\to K\) taking an ultrafilter to the coordinatewise limit of the rows is a continuous surjection from a compact space to a Hausdorff space, hence a quotient map. If \(p=\pi(U)\) and \(q=\pi(W)\), put
\[
F(p,q)=\lim_{a\to U}q(a)=\lim_{b\to W}p(b).
\]
The first expression does not use the lift of \(q\); the second does not use the lift of \(p\). The equality just proved makes \(F\) well-defined and symmetric. For fixed \(q\), the continuous function \(U\mapsto\lim_{a\to U}q(a)\) on \(\beta V\) is constant on the fibres of \(\pi\), so it descends to a continuous function on \(K\). Symmetry gives continuity in the other variable. We have \(F(p_x,p_y)=E(x,y)\) and, more generally, \(F(p,p_y)=p(y)\). Distinct points of \(K\) are therefore separated by the slices against realized rows.

The diagonal of \(F\) vanishes. Indeed, if \(F(p,p)=1\), inductively select realized rows \(p_{x_n}\) from the intersection of the open sets \(F(p,-)^{-1}(1)\) and \(F(p_{x_i},-)^{-1}(1)\), \(i<n\). Each of these sets contains \(p\), by symmetry and the induction hypothesis, and the realized rows are dense. The selected vertices form an actual infinite clique; irreflexivity prevents repetitions. This contradicts our assumption.

## 2. Why the compactum has countable coordinate supports

The injection \(p\mapsto F(p,-)\) embeds \(K\) homeomorphically into \(C_p(K)\), the real continuous functions with the pointwise topology: the map is continuous by separate continuity, point-separating as above, and \(K\) is compact. Its image is norm bounded by 1 and pointwise compact. Grothendieck's theorem makes it weakly compact in the Banach space \(C(K)\), with the same topology. Thus \(K\) is Eberlein compact. The Amir–Lindenstrauss representation theorem implies that \(K\) is homeomorphic to a compact subset of a product of real lines whose points each have at most countably many nonzero coordinates. Fix such coordinates \(\Gamma\), and henceforth identify \(K\) with that subset. Adding countably many unused zero coordinates does not change \(K\).

Here is a direct countable closure argument for the kernel-compatible coordinate projections. It does not require elementary submodels. Every continuous map \(F(u,-):K\to\{0,1\}\) is determined by a finite set of coordinates: cover \(K\) by basic cylinders on which this map is constant, take a finite subcover, and take the union of its finite coordinate sets. Fix one such determining set \(D(u)\) for each \(u\in K\).

For each \(x\in V\), start with \(T_0=\operatorname{supp}(p_x)\) together with a fixed countably infinite set of dummy coordinates. Given countable \(T_n\), consider every cylinder given by rational open intervals on a finite subset of \(T_n\) that meets \(K\). There are countably many such cylinders. For each choose one point \(u\in K\) in that cylinder; denote the set of the chosen points by \(A_n\). Put
\[
T_{n+1}=T_n\ \cup\ \bigcup_{u\in A_n}\bigl(\operatorname{supp}(u)\cup D(u)\bigr),
\qquad S_x=\bigcup_{n<\omega}T_n,\quad A=\bigcup_{n<\omega}A_n.
\]
The sets \(T_n,S_x,A\) are countable. Write \(S=S_x\) temporarily and let \(r_S z\) be \(z\) on \(S\) and zero elsewhere.

For every \(z\in K\), the point \(r_Sz\) is in the **full product** closure of \(A\): given a basic neighbourhood, its finitely many coordinate restrictions on \(S\) all occur in some \(T_n\). Shrink these restrictions to suitable rational open intervals containing the corresponding values of \(z\). Their cylinder meets \(K\) at \(z\), so one of its witnesses belongs to \(A_n\). Every chosen witness is zero outside \(S\), just like \(r_S z\), so that same witness satisfies every original restriction outside \(S\) as well. Since \(K\) is compact and the ambient product is Hausdorff, this proves \(r_Sz\in K\). Conversely every point of \(\overline A\) vanishes outside \(S\), and \(r_S\) fixes every point supported on \(S\). Consequently
\[
r_S[K]=\overline A=\{z\in K:\operatorname{supp}z\subseteq S\}=:K_S.
\]

For \(u\in A\) we have \(D(u)\subseteq S\), hence \(F(u,z)=F(u,r_Sz)\) for all \(z\in K\). For fixed \(z\) both sides are continuous in \(u\); the equality extends to **every \(u\in K_S\)**. Apply this construction at each vertex. In particular \(p_x\) is supported on \(S_x\). For two vertices \(x,y\), the preceding invariance and symmetry give
\[
E(x,y)=F(p_x,p_y)=F(p_x,r_{S_x}p_y)
=F(r_{S_y}p_x,r_{S_x}p_y).
\]
For the last equality, \(r_{S_x}p_y\) is supported on \(S_y\), since \(p_y\) is. The two final arguments are obtained from \(p_x,p_y\) by zeroing off \(S_x\cap S_y\). If \(p_x,p_y\) agree on that intersection, the two arguments coincide and \(F\) vanishes there. We have proved an actual coordinate certificate for every edge:
\[
E(x,y)\quad\Longrightarrow\quad
\exists\gamma\in S_x\cap S_y\quad p_x(\gamma)\ne p_y(\gamma).
\]

## 3. The countable edge cover

Well-order \(V\) and \(\Gamma\). Enumerate each \(S_x\) injectively as \(s_0(x),s_1(x),\ldots\), arranging that every \(S_x\) is countably infinite by including a fixed sequence of distinct dummy coordinates in the initial sets. For each edge \(x<y\), choose a coordinate certificate \(\gamma=s_i(x)=s_j(y)\) and disjoint rational open intervals \(I,J\) containing \(p_x(\gamma),p_y(\gamma)\), respectively. Give the edge the countable tag \((i,j,I,J)\). A monochromatic triangle \(x<y<z\) would have a single witness coordinate on its three edges: the two leaving \(x\) use its same \(i\)-th slot and the two entering \(z\) use its same \(j\)-th slot. At \(y\) the value on that coordinate would belong to both \(I\) and \(J\), impossible.

For the stronger layer description, if \(i=j\), the two disjoint intervals directly give a cut. If \(i\ne j\), split the layer further by the two endpoint signs comparing \(s_j(v)\) with \(s_i(v)\) in the fixed well-order. Different signs give a bipartite layer. For equal signs send each incident \(v\) to the increasing rearrangement of \((s_j(v),s_i(v))\). Along every edge \(x<y\), the equality \(s_i(x)=s_j(y)\) identifies the second coordinate of one of these increasing pairs with the first of the other. The map is a homomorphism to the ordinary shift graph on ordered pairs. The cover has countably many layers.

Finally suppose \(G\) is \(K_4\)-free and has no countable triangle-free edge cover. It has no infinite clique, so the theorem forces an actual infinite cross pattern. Colour each pair of indices by the two internal adjacency bits on its \(a\)-side and its \(b\)-side. Infinite Ramsey gives a common infinite homogeneous set of indices. Neither internal bit can be 1, by \(K_4\)-freeness. Restricting both sequences to this same increasing set preserves the strict cross pattern and makes the copy induced.

## Sources and scope

* For the local model-theoretic background, Y. Halevi, I. Kaplan, S. Shelah, [*Infinite cliques in simple and stable graphs*](https://doi.org/10.2140/mt.2025.4.231), *Model Theory* 4 (2025), Fact 2.1 and Fact 3.9; Proposition 3.11 concerns **vertex** chromatic number at successor cardinality. The arguments above need no simplicity of the complete theory, uniform finite bound on ladders, or cardinal arithmetic.
* I. Ben Yaacov, [*Model theoretic stability and definability of types, after A. Grothendieck*](https://math.univ-lyon1.fr/~begnac/articles/Grothendieck.pdf), especially Fact 2 and the discussion of stability relative to one model. Our ultrafilter recursion spells out the double-limit obstruction inside the actual graph.
* H. P. Rosenthal, [*The heredity problem for weakly compactly generated Banach spaces*](https://www.numdam.org/item/CM_1974__28_1_83_0.pdf), *Compositio Math.* 28 (1974), Lemma 3.2, for bounded pointwise-compact families of continuous functions. E. Michael and M. E. Rudin, [*A note on Eberlein compacts*](https://msp.org/pjm/1977/72-2/pjm-v72-n2-p17-s.pdf), *Pacific J. Math.* 72 (1977), pp. 487–495, following Theorem 6.1, for Eberlein \(\Rightarrow\) Corson compactness.

This is stronger than a weak-subgraph assertion obtained from high vertex chromatic number. Hajnal–Komjáth's weak half-graph embedding allows extra cross edges; here every missing cross edge is a genuine nonedge and both sides are independent. Large vertex chromatic number alone cannot force this: the increasing-pair shift graphs have arbitrarily large chromatic number and no triangles, while their adjacency test is a fixed disjunction of coordinate equalities and hence has no infinite cross ladder (Halevi–Kaplan–Shelah, Facts 2.6 and Lemma 2.10).

The double-limit recursion, the truncation identity on the entire projected compactum, and the separate thinning to an induced ladder have been independently reviewed. These are written deductions from the cited mathematics; there is no native Lean or upstream resolution claim.
