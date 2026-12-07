# When can every graph have countably certifiable nonedges?

For a graph on a whole binary cube, a pair of vertices has a countable certificate of nonadjacency if fixing some countably many coordinates at each vertex guarantees that all pairs of extensions are nonadjacent. This includes the pairs consisting of a vertex twice. Equivalently the ordered edge relation is closed in the square of the countable-support topology.

**Theorem (ZFC).** The following are equivalent for every infinite cardinal \(\lambda\).

1. Every countably complete ultrafilter on a set of size \(\lambda\) is principal.
2. Every simple graph of size \(\lambda\) has an induced copy in a full binary cube whose graph has countable nonedge certificates and whose other points are isolated.
3. Every triangle-free graph of size \(\lambda\) admits some graph homomorphism into a simple graph on a full binary cube with countable nonedge certificates.

Thus the obstruction is exact already for homomorphisms from triangle-free graphs. In (2) all nontrivial cliques and all palettes of clique-free edge covers are preserved because only isolated vertices have been added. The coordinate set can be taken to be \(\mathcal P(V)\). Equivalently, (1) holds below the first measurable cardinal, and at every size if there is no measurable cardinal.

## The principal-point representation

Encode \(v\in V\) by \(p_v=\{A\subseteq V:v\in A\}\). Given \(p\in 2^{\mathcal P(V)}\), every countable coordinate inspection of \(p\) is realized by one of the \(p_v\) precisely when \(p\) is a countably complete ultrafilter. In one direction, a realization testing \(A,B\) proves upward closure when \(A\subseteq B\); testing \(A,A^c\) gives the ultrafilter decision. Test a countable collection together with its intersection to obtain closure under countable intersections, including the empty intersection. In the other direction take the intersection of the ultrafilter-selected sides of all tested subsets. This belongs to the proper ultrafilter and has an element realizing every bit. This is the familiar discrete-space realcompactification argument. [Dow, *Maximal realcompact spaces and measurable cardinals*, p. 3](https://webpages.charlotte.edu/~adow/Maxl.pdf#page=3)

Given a graph \(G\) on \(V\), take the closure \(R_G\) of the pairs \((p_x,p_y)\) for edges \(xy\), using countable coordinate inspections at both endpoints. A pair in the closure necessarily consists of countably complete ultrafilters \(U,W\). It belongs to the closure exactly when
\[
       (\forall A\in U)(\forall B\in W)(\exists x\in A)(\exists y\in B)\ x\sim_G y .
\]
Indeed singleton inspections of the coordinates \(A,B\) give necessity. Conversely the two sets of points realizing the given countable inspections are respectively members of \(U,W\). On principal points this relation is the original adjacency. Under (1) these are its only possible endpoints, giving (2). Statement (2) implies (3).

## Why the ultrafilter obstruction applies to every cube representation

Let \(f:V\to 2^I\) preserve edges into any simple graph \(H\) with countable nonedge certificates. For a countably complete \(U\) set
\[
       i\in f_U\quad\Longleftrightarrow\quad\{v:i\in f(v)\}\in U.
\]
Agreement with \(f_U\) on each countable coordinate set pulls back to a member of \(U\). A nonedge certificate at \((f_U,f_W)\) would consequently give an empty rectangle \(A\times B\), \(A\in U,B\in W\), in the original edge relation. Thus \(R_G(U,W)\) forces \(H(f_U,f_W)\). In particular a certificate at the diagonal \((f_U,f_U)\) gives an independent member of \(U\): intersect the two sets requiring agreement with its two sides. This last assertion uses only nonedge certificates at the diagonal.

## A triangle-free counterexample when (1) fails

Let \(U\) be a nonprincipal countably complete ultrafilter on \(V\), and fix a linear order on \(V\). On \(V^2\) join \((a,b)\) to \((b,c)\) when \(a<b<c\) or \(a>b>c\), and include the reversed edges. The increasing and decreasing pairs belong to separate components, and equal pairs are isolated. Each part is an ordinary shift graph. Three successive pairs cannot close a triangle while their endpoints increase strictly; reversing the order handles the other part. [Shift graphs and their infinite analogues in *The chromatic number of finite type-graphs*](https://doi.org/10.1016/j.jctb.2016.10.004)

The iterated ultrafilter \(D=U\otimes U\) is countably complete. A set \(A\subseteq V^2\) belongs to \(D\) when the set of \(a\) with \(A_a=\{b:(a,b)\in A\}\in U\) belongs to \(U\). The diagonal is \(D\)-null since \(U\) contains no singleton. For each \(A\in D\), restrict it to the one of the increasing or decreasing parts belonging to \(D\), obtaining \(B\in D\). Put \(L=\{a:B_a\in U\}\). Choose \(a\in L\), \(b\in B_a\cap L\), and \(c\in B_b\). These give two adjacent vertices of \(A\). No member of \(D\) is independent. The preceding diagonal argument excludes a homomorphism into every target in (3). Finally \(|V^2|=|V|\) for infinite \(V\), proving the converse at the same cardinal.

## Formal verification and scope

The strict supplemental Lean replay checks all 18 declarations in the three ordinary modules `CoordinateUltrafilters.lean`, `ShiftCertificates.lean`, and `NonedgeThreshold.lean`, culminating in `W868.NonedgeThreshold.sharp_threshold`. The direct-image construction with its isolated remainder is `all_graphs_embedding`. The exact source, checksum and axiom reports accompany this note. The supplemental version is Lean 4.37.0-rc2; the upstream pin is Lean 4.33.1.

For Erdős 595 this gives a permissible form of a witness whose size is below the first measurable, should such a witness exist. The shift graph itself is triangle-free and has a one-layer triangle-free edge cover. This theorem supplies a sharp representation criterion and leaves the original existence question open.
