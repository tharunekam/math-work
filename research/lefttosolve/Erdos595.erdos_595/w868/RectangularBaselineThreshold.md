# A sharp cardinal bound for capture by ground partial assignments

Let \(M\) be a ground model of ZFC, \(X=\omega_1^M\), and \(Z\) a ground well-ordered set. Put \(I=X\times Z\). The left vertices of a bipartite graph are the rows \(\alpha\in X\). Its right vertices are pairs \(y=(j,k)\) from \(Z\), with \(j<k\). For an assignment \(f:I\to2\) select the edge \(\alpha y\) precisely when
\[
                  f(\alpha,j)=0,\qquad f(\alpha,k)=1.
\]
Let \(f\) be the generic assignment in either the product Cohen or the product random extension on \(I\).

A countable family of **individual ground partial assignments** \(b_n:I\rightharpoonup2\), together with extension-countable supports \(S_n(v)\) at the vertices, captures every selected edge exactly when
\[
                            |Z|^M\le(2^{\aleph_1})^M.
\]
Capture means that, for one \(n\) per selected edge, each defined baseline value agrees with its requirement and each still-undefined required coordinate belongs to \(S_n(\alpha)\cup S_n(y)\). The list of ground assignments may itself be new. This is a written theorem about the hypothesis of the finite-patch descent result. The graphs in this example are bipartite. [Ground descent with partial baselines](ConditionedPatchForcingDescent.md)

## At or below the bound

Choose distinct branches \(t_j\in2^{\omega_1}\) for \(j\in Z\) in \(M\). Encode every binary function with countable ordinal domain by a real, using a ground injection. There are only continuum many such functions, since each domain is countable and there are \(\aleph_1\) possible domains. Put
\[
                     h(\alpha,j)=\operatorname{code}(t_j\!\upharpoonright\alpha).
\]
For every integer \(d\) and Boolean table \(a:2^d\to2\), take the ground assignment \(b(\alpha,j)=a(h(\alpha,j)\!\upharpoonright d)\). These countably many assignments realize any prescribed bits on a pair with distinct codes.

For \(y=(j,k)\), let \(\beta\) be the first position where \(t_j,t_k\) differ. The codes \(h(\alpha,j),h(\alpha,k)\) differ whenever \(\alpha>\beta\). Use the total assignments on these edges. Include one everywhere-undefined baseline and put at \(y\) the two coordinates \((\alpha,j),(\alpha,k)\) for all \(\alpha\le\beta\). These form a countable ground set and capture every exceptional row. This side works for every assignment in any extension preserving \(\omega_1\), with the displayed ground baselines and supports.

## Above the bound

In a ccc forcing extension, any countable list of elements of a fixed ground set lies in a ground countable subset. To see this, take in the ground maximal antichains deciding each of the countably many terms, below a condition forcing the list to have the stated type. Thus it suffices to defeat every ground countable family \(B\) of partial assignments. Allow any extension sequence using members of \(B\) and any countable endpoint supports.

In \(M\) record the entire column of baseline values at \(j\in Z\), indexed by \(X\times B\), using three symbols for zero, one and undefined. There are at most \(3^{\aleph_1}=2^{\aleph_1}\) column records. If \(|Z|>2^{\aleph_1}\), some record occurs at least \(\aleph_2\) times, since \(2^{\aleph_1}\cdot\aleph_1=2^{\aleph_1}\). Choose a ground family \(Y\) of \(\aleph_2\) disjoint pairs of such columns. For an actual edge \(\alpha(j,k)\), with \((j,k)\in Y\), the two required bits are opposite. Every \(b\in B\) has the same partial value at \((\alpha,j),(\alpha,k)\), so any baseline admissible for that edge is undefined at both coordinates.

For each fixed \(y\in Y\), its selected neighbours are unbounded in \(\omega_1\) with Boolean value one. In every tail of rows choose countably many fresh rows. Their selection events use disjoint bits and each has probability \(1/4\), so the chance that all miss is zero. For Cohen forcing any finite condition can be extended on a fresh row to select that edge. Taking the meet of the truth values over ground rows, columns and baseline families gives the simultaneous statements in the extension. Both forcings preserve \(\aleph_1,\aleph_2\).

Let \(S(v)=\bigcup_n S_n(v)\). For a fixed \(\alpha\), its countable set \(S(\alpha)\) touches the two required coordinates for at most countably many columns of \(Y\), since the column pairs are disjoint. The \(\aleph_1\) left vertices together touch at most \(\aleph_1\) such columns. Choose \(y=(j,k)\in Y\) outside them. Uncountably many \(\alpha\) have a selected edge to \(y\). Its baseline leaves both requirements undefined and its left support contains neither coordinate. The right support \(S(y)\) would have to contain distinct coordinates for uncountably many rows. This contradiction proves the upper-side failure.

## A version with essential clique conflicts

The same bound persists with a complete possible core and a genuine four-clique obstruction for every literal in every core edge predicate. Give the core vertices \(X\sqcup[Z]^2\) a ground well-order in which all left vertices precede all right vertices, and add a separate independent bit \(g_v\) at each vertex. For every core pair \(v<w\), include the requirements \(g_v=0,g_w=1\). On a rectangular core pair retain its two matrix requirements as well. Write \(p_e\) for this finite, internally consistent prescription. Every core pair is possible. Each selected core is bipartite by its role bits.

For each core edge \(e=vw\) and each literal \(\ell\in p_e\), add two private vertices \(a,b\). The four edges from \(\{v,w\}\) to \(\{a,b\}\) require \(p_e\setminus\{\ell\}\). The opposite edge \(ab\) requires these same literals and the opposite of \(\ell\). There are no other edges involving those private vertices. When all other literals match, the block is a diamond, with exactly one of \(vw,ab\) present. Otherwise it has no selected edges. Any four-clique involving a private vertex would have to lie in its block, and the selected core is bipartite. Every actual edge lies in a triangle. Dropping \(\ell\) from \(p_e\) while keeping the other predicates, or weakening them, permits the complete four-clique obtained by setting the other literals true and \(\ell\) false.

For the positive bound, leave the new role coordinates undefined in every baseline and put \(g_v\)'s coordinate in the support of \(v\). Each private vertex lists all coordinates of its own finite block for use with the everywhere-undefined baseline. Above the bound use the same homogeneous columns in the matrix coordinates. There are \(\aleph_2\) right vertices \(y\in Y\) with \(g_y=1\), since every tail in a ground enumeration of \(Y\) has such a vertex with Boolean value one. For each such \(y\), unboundedly many rows have \(g_\alpha=0\) and the two required matrix bits. The independent trial probability on distinct rows is now \(1/8\). The preceding support contradiction applies on those edges.

Above the bound, the possible core has a ground clique of size greater than the ground continuum. By Erdős–Rado this possible graph admits no countable ground cover by \(K_4\)-free graphs. Each actual graph still has a proper four-colouring, using its two role classes and two further colours for the private vertex pairs. This construction separates descent hypotheses even in the presence of essential clique conflicts. It supplies no Erdős 595 witness. [Erdős and Rado, *A partition calculus in set theory* (1956)](https://www.renyi.hu/~p_erdos/1956-02.pdf)
