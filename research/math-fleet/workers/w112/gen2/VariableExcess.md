# Arbitrary fixed excess over codimension

Let \(k=m-n\), and let \(t\ge3\). If
\[
k\ \ge\ \max\!\left\{3t+5,\binom{t}{\lfloor t/2\rfloor}+2t+3\right\},
\]
then any family of at most \(k+t\) unused \(n\)-ridges covering all bad \((n+1)\)-sets suffices for integral-acyclic completion under the W112 complete-lower-skeleton reduction of MO-364725. For instance \(t=3\) is permitted for every \(k\ge14\). For \(t=2\) the [stronger bound in all codimensions](TwoExtraMarks.md) is already available. This mathematical result leaves the unrestricted problem open.

The carrier, relative duality, and prism argument received independent W112 review. The argument extends the shared W112 one-facet cochain restriction criterion, the earlier sparse-column completion criterion, and the \(t=1,2\) nerve arguments. Its new ingredient is a bound on the number of vertices supporting a nonzero class inside a suitable full link. We use reduced, integral simplicial homology and cohomology throughout, with ambient label sets retained even when some labels are not vertices. Naturalities used below come from the signed complement description of [combinatorial Alexander duality](https://arxiv.org/abs/0710.1172) and the nerve theorem for covers by simplices.

## The physical statement and induction

For fixed \(k\), write \(P(t)\) for the statement that any union \(B\) of at most \(k+t\) simplices, each on \(k\) vertices, has a basis of \(G(B)=\widetilde C^{k-2}(B)/\delta\widetilde C^{k-3}(B)\) drawn from its actual \((k-2)\)-face cochains. This implies the claimed completion by the [physical quotient reduction](SmallUnusedCover.md). The existing \(t=2\) proof gives \(P(2)\): if a top facet has no private ridge, deleting it leaves both cochain groups defining \(G(B)\) unchanged. Thus the smaller-family reduction also applies to the physical group itself.

Proceed inductively at the same \(k\). The numerical bound for \(t\) implies the bound for every smaller excess at least three. By \(P(t-1)\) we need only handle exactly \(s=k+t\) labeled facets. If some facet lacks a private ridge, delete it as above. Otherwise the top coboundary \(G(B)\to\mathbb Z^s\) maps private ridge cochains onto each signed coordinate unit, and its kernel is \(\widetilde H^{k-2}(B)\). If that kernel vanishes the private cochains give a physical basis.

Let \(N\) be the nerve of the facets, and \(D=N^*\) its Alexander dual on the \(s\) labels, so \(\widetilde H^{k-2}(B)\cong\widetilde H_{t-1}(D)\). Every minimal nonface \(F\) of \(D\) is the exact set of labels omitting a particular ground vertex from their facets: a set of deleted labels is forbidden precisely when its complement has nonempty common intersection. Distinct minimal nonfaces have distinct witnesses. Therefore each label \(i\) is omitted by at most \(k\) minimal nonfaces, since the corresponding witnesses belong to its \(k\)-vertex facet.

If \(N\) is a simplex its higher cohomology vanishes. If \(D\) has a ghost \(i\) (the singleton is absent), deleting that label makes the remaining nerve a simplex, so the old \(\widetilde H^{k-3}\) vanishes. In all other cases suppose \(\widetilde H_{t-1}(D)\ne0\) and all singletons are faces. It suffices to find \(i\) with \(\widetilde H_{t-1}(\operatorname{link}_iD)=0\): after deleting facet \(i\), the old nerve has dual \(\operatorname{link}_iD\) on \(s-1\) labels, and
\[
(s-1)-(k-3)-3=t-1.
\]
Thus the old \(\widetilde H^{k-3}\) vanishes. Use \(P(t-1)\) to obtain an old physical basis and the [one-facet restriction lemma](SmallUnusedCover.md) to lift it.

## A proper minimal support has at most twice the homological parameter

Here is the support lemma independently of the covering problem. Suppose \(K\) is a complex on \(S\) labels such that each label is omitted by at most \(S-u\) minimal nonfaces. Assume \(\widetilde H_{u-1}(K)\ne0\), \(u\ge1\). Choose an inclusion-minimal ground subset \(C\) for which the homology of the induced complex \(J=K|C\) has nonzero image in \(\widetilde H_{u-1}(K)\). If some label lies outside \(C\), then \(L=|C|\le2u\).

For \(u=1\), use two vertices from different components. For \(u\ge2\) suppose for contradiction \(L>2u\); all dual cohomological degrees used below are positive when needed. Write \(F_1,\ldots,F_M\) for the minimal nonfaces of \(J\). They are minimal in \(K\) as well. The dual \(A=J^*\) on \(C\) is covered by the simplices \(\Delta(C\setminus F_j)\). A vertex not occurring in any \(F_j\) would be a cone vertex of \(J\), so the \(F_j\) cover \(C\). Since \(\widetilde H^{L-u-2}(A)\ne0\), the nerve of this cover has at least \(L-u\) facets' labels: a complex on \(d+1\) or fewer vertices has no reduced cohomology in degree \(d\). Thus \(M\ge L-u\).

For every label \(v\) exterior to \(C\), there is a minimal nonface \(W_v\subseteq C\cup\{v\}\) containing \(v\). Otherwise \(v\) would cone every face of a representative nonzero class on \(C\), making its ambient image zero. Distinct exterior labels have distinct such witnesses. A fixed exterior label misses all \(M\) core minimal nonfaces and the \(S-L-1\) witnesses of the other exterior labels. Hence \(M+S-L-1\le S-u\), or \(M\le L-u+1\).

**First case, \(M=L-u\).** The auxiliary nerve \(P\) on the \(M\) indices has nonzero \(\widetilde H^{M-2}\), so it is the whole boundary of the simplex on those indices. Indeed a proper subcomplex of that boundary misses a facet, and the resulting top cohomology vanishes by the private boundary-face argument in the \(k+1\) proof. Thus every \(F_j\) has a private ground vertex. If a particular \(F_j\) has only the private vertex \(x\), deleting \(x\) from \(A\) removes the nerve facet consisting of all labels except \(j\), since the other \(F_l\) then cover \(C-x\). Its nerve is a proper subcomplex of the same boundary. Consequently \(\widetilde H^{M-2}(A-x)=0\). The relative complement identification below gives \(\widetilde H_{u-1}(J,J-x)=0\). The map from \(\widetilde H_{u-1}(J-x)\) onto \(\widetilde H_{u-1}(J)\) would be surjective, contrary to the choice of \(C\). Every \(F_j\) has at least two private vertices, so \(L\ge2M=2L-2u\), a contradiction.

**Second case, \(M=L-u+1\).** Let \(E=P^*\) on the \(M\) indices. Its faces are collections of indices that can be deleted while the other \(F_j\) still cover \(C\). Thus its actual vertices are the individually removable indices; call all others essential. For \(x\in C\), let \(E_x\) use the same rule with \(C-x\) in place of \(C\), keeping the same index set, so \(E\subseteq E_x\).

We record the maps controlling a deletion, including its degree shift. For \(d=u-1\), the absolute projection to relative homology corresponds to cohomological restriction
\[
\begin{array}{ccc}
\widetilde H_d(J)&\longrightarrow&H_d(J,J-x)\\
\downarrow\cong&&\downarrow\cong\\
\widetilde H^{L-d-3}(A)&\longrightarrow&\widetilde H^{L-d-3}(A-x).
\end{array}
\]
At the chain level, complementing an oriented \(d\)-face gives a relative cochain of degree \(L-d-2\) on \((\Delta(C),A)\). Quotienting by chains of \(J-x\) retains precisely the basis faces containing \(x\), whose complements lie in \(\Delta(C-x)\). This is restriction to \((\Delta(C-x),A-x)\), using the same orientation signs on the surviving complement coordinates. The connecting homomorphisms of the two full simplices give the displayed degree \(L-d-3\). Equivalently, \(H_d(J,J-x)=\widetilde H_{d-1}(\operatorname{link}_xJ)\) and its dual on \(C-x\) is \(A-x\).

The covers of \(A-x\) and \(A\) by the corresponding \(M\) simplices induce an inclusion of their nerves \(P_x\subseteq P\), allowing any empty realizations as unused labels. By naturality of the simplex-cover nerve isomorphism, the lower horizontal arrow is cohomological restriction to \(P_x\). Applying Alexander duality a second time, now on the **same** \(M\) indices, sends this restriction to the ordinary inclusion
\[
\widetilde H_0(E)\longrightarrow\widetilde H_0(E_x),
\qquad M-(L-u-2)-3=0.
\]
The equivalent signs of the complement conventions do not change either kernel.

The nonzero map \(\widetilde H_{u-1}(J)\to\widetilde H_{u-1}(K)\) thereby induces a nonzero homomorphism from \(\widetilde H_0(E)\). For each \(x\), its kernel contains the kernel of \(\widetilde H_0(E)\to\widetilde H_0(E_x)\), by the relative homology sequence and minimality of \(C\). Fix one vertex of \(E\) as a reference and compare the images of the vertex differences with that reference. There are two nonempty groups of old vertices, of sizes \(a,b\), with distinct images across the partition: take one equality class and its complement. No old vertices in opposite groups are connected in any \(E_x\).

A cross pair \(i,j\) therefore has at least two ground vertices that lie in exactly \(F_i,F_j\). Each individual index is removable. A simultaneous deletion must fail, and a sole such ground witness would cease to block that deletion on ignoring it. The witnesses for different pairs are disjoint. Each of the \(g=M-a-b\) essential indices has a private vertex. If its private vertex \(x\) is unique, it becomes an actual vertex of \(E_x\), and cannot be adjacent to old vertices of both groups. A nonadjacent old vertex \(j\) therefore requires a second ground witness covered by exactly this essential index and \(j\); its private \(x\) is being ignored and \(j\) has no private ground vertex. These extra witnesses are different for the different essential indices and distinct from the cross-pair witnesses. Thus
\[
L\ge2g+2ab\ge2g+2(a+b-1)=2M-2=2L-2u,
\]
again contrary to \(L>2u\). This completes the support lemma.

## Obtaining a small support in a full link

For a vertex \(i\), every minimal nonface \(F\) of \(\operatorname{link}_iK\) lifts to a minimal nonface of \(K\) among \(F,F\cup\{i\}\): a proper subset of \(F\) adjoins \(i\) to a face. Distinct \(F\) have distinct lifts. Thus the same numerical omission allowance \(k\) holds in a full link on one fewer label, with parameter one smaller.

Begin with \(D\) and parameter \(t\). If its minimal support has an exterior vertex, the support lemma applies. If the support instead consists of every label, every deletion has zero image in that homology group. For positive homological degree, the relative sequence of any vertex gives nonzero homology one degree lower in its **full** link in the current complex. Descend and repeat, never replacing a full link by a link only in a proper restricted support. In degree zero one can simply choose vertices from two distinct components. Therefore there is a face \(T\) with \(r=|T|<t\) and a set \(C\) disjoint from \(T\), of size \(L\le2(t-r)\), supporting a cycle with nonzero image in \(\widetilde H_{t-r-1}(\operatorname{link}_T D)\).

## A vertex that contracts every cycle in one link

There are \(b=s-r-L\ge k-t\) labels outside \(T\cup C\). The complex \((\operatorname{link}_T D)|C\) has at least \(L-(t-r)\) minimal nonfaces, by the same nerve count (in the smallest sphere degree this just says that there is at least one). Each lifts to a distinct minimal nonface of \(D\) on \(T\cup C\): choosing a minimal forbidden subset of \(T\cup F\) for a minimal restricted-link nonface \(F\) recovers \(F\) upon removing \(T\).

Each exterior index \(v\) has a distinct witness \(W_v=\{v\}\cup P_v\), \(P_v\subseteq T\cup C\), which is a minimal nonface of \(D\). Otherwise \(v\) would cone the chosen cycle in \(\operatorname{link}_T D\). More precisely, take a cycle simplex \(\sigma\) or the empty face for which \(T\cup\{v\}\cup\sigma\) is forbidden, and select a minimal forbidden subset; it must contain \(v\) since \(T\cup\sigma\) is a face. This selects at least \(b+L-(t-r)=s-t=k\) distinct minimal nonfaces including the core lifts. Each exterior index belongs to just its own selected witness and therefore omits at least \(k-1\) selected faces. It can omit at most one other minimal nonface.

Any two additional minimal nonfaces together contain all \(b\) exterior labels. Since \(k\ge3t+5\) gives \(b\ge k-t>2(t+2)\), at most one additional minimal nonface has size at most \(t+2\). Call all exterior indices outside this extra face clean; if there is no such face, all are clean.

The clean obstruction types are subsets of one set of size at most \(t\). To see this let \(Z\) be the simplicial support of the small nonzero cycle in \(\operatorname{link}_T D\), including its subfaces, of dimension \(d=t-r-1\). Suppose each maximal face can be extended in this link by some clean exterior vertex. The same holds for every nonempty face \(\sigma\) of \(Z\); choose such an extension \(v_\sigma\). On the barycentric subdivision of \(Z\), the usual simplicial approximation to the original map takes each vertex \(\sigma\) to an old vertex \(p(\sigma)\in\sigma\). The map sending this vertex instead to \(v_\sigma\) has the same induced map on degree-\(d\) homology. In the usual prism triangulation for a flag \(\sigma_0\subsetneq\cdots\subsetneq\sigma_h\), the mixed simplex has old entries \(p(\sigma_0),\ldots,p(\sigma_j)\) and clean entries \(v_{\sigma_j},\ldots,v_{\sigma_h}\). All old entries lie in \(\sigma_j\), and each clean entry was chosen to extend a face \(\sigma_l\supseteq\sigma_j\). A forbidden subset of this mixed simplex together with \(T\) would have to meet a clean entry. Its size is at most \(r+h+2\le t+1\), so it could only be that entry's own selected \(W\). But that would forbid the chosen extension of \(\sigma_l\). This gives the prism in the full link, including the case \(d=0\).

The resulting exterior cycle bounds by coning to one fixed assigned clean exterior vertex. Each simplex needed in this cone, together with \(T\), still has at most \(t+1\) vertices. Any used exterior was individually compatible with \(T\), so its own obstruction requires an old core vertex outside \(T\). No other minimal nonface of the required size can obstruct the cone. This argument needs only the indicated truncated skeleton of the exterior vertex set. As the original class was nonzero, there must instead be a face \(\sigma\) which is blocked by every clean exterior. Its failure to extend by \(v\) forces \(P_v\subseteq T\cup\sigma\), of size at most \(r+d+1=t\).

There are more than \(\binom{t}{\lfloor t/2\rfloor}\) clean indices, since
\[
b-(t+2)\ge k-2t-2>\binom{t}{\lfloor t/2\rfloor}.
\]
Applying Sperner's theorem to the Boolean lattice on \(T\cup\sigma\) gives distinct clean \(i,j\) with \(P_i\subseteq P_j\), with equality allowed.

In \(\operatorname{link}_iD\) adjoining \(j\) to any face \(\sigma\) of dimension at most \(t-1\) stays in the link. Otherwise a minimal nonface inside \(\{i,j\}\cup\sigma\) must contain \(j\); it has size at most \(t+2\), so must be \(W_j\). But then \(P_i\subseteq P_j\subseteq\sigma\), and \(W_i\) already forbids \(\{i\}\cup\sigma\), a contradiction. This includes the empty face. The cone on the oriented simplices in any integral \((t-1)\)-cycle is consequently a filling and \(\widetilde H_{t-1}(\operatorname{link}_iD)=0\). The one-facet induction proves \(P(t)\) and the stated completion bound.

The core-support proof is independent of the finite computations at excess two, which enter only through the initial uniform physical-basis theorem. No Lean verification of this variable-excess argument is asserted.
