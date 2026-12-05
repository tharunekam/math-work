# Pentagon counts in the distance-two sphere

Let \(G\) be a finite simple graph of girth at least five, with independence number \(a\). Fix a vertex \(v\) of degree \(d\). Write \(B_i=N(i)\setminus\{v\}\) for \(i\in N(v)\), \(b_i=|B_i|\), \(M=\sum_i b_i\), and \(q=a-d\). For \(T\subseteq N(v)\) of size \(t\) let \(Y_T=G[\bigcup_{i\in T}B_i]\), \(y_T=|V(Y_T)|\), and \(K_t=\min(q+t,a-1)\).

The branches are independent, pairwise disjoint, and contain no vertex of \(N[v]\). Each vertex in one branch has at most one neighbor in any given other branch. These facts follow by closing a triangle or a four-cycle through the relevant branch root(s). In particular every pair of branches induces a matching together with isolated vertices. A maximum independent set of \(Y_T\) can be augmented by all of \(N(v)\setminus T\), or by \(v\). Consequently \(\alpha(Y_T)\le K_t\). In particular \(b_i\le q+1\), equivalently \(d(v)+d(i)\le a+2\) on every edge.

## The averaged bound and the matching refinement

Every edge of \(Y_T\) gives exactly one pentagon through \(v\) whose two first neighbors belong to \(T\). For a uniform \(t\)-set of branches, each such pentagon is counted with probability \(t(t-1)/(d(d-1))\). For \(2\le t\le d\), one has \(K_t\ge1\). The independence-number form of Turán's bound gives \(2e(Y_T)\ge y_T^2/K_t-y_T\), including \(y_T=0\). Write \(P_v\) for the number of pentagons through \(v\). The exact second moment gives
\[
2P_v\ \ge\
\frac{d(d-1)}{t(t-1)}
\left[
\frac{(tM/d)^2+\dfrac{t(d-t)}{d(d-1)}
       \sum_i (b_i-M/d)^2}{K_t}
-\frac{tM}{d}
\right].
\]
This specializes to the proposed formula upon dropping the nonnegative variance. For a pair, independence equals its number of vertices minus its matching size \(e_{ij}\). Summing the resulting individual lower bounds gives
\[
P_v=\sum_{i<j} e_{ij}
\ \ge\ \sum_{i<j}\max(0,b_i+b_j-K_2).
\]

## Three branches and the global degree bound

For three distinct branches the induced graph has maximum degree at most two. On any cycle a vertex's two neighbors have two different branch labels, both different from its own. Hence the labels repeat cyclically in groups of three. Every cycle length is divisible by three and triangle-freeness excludes length three. The shortest possible odd cycle has nine vertices.

Write \(c\) for the number of odd cycle components of this three-branch graph, \(y\) for its order, and \(p\) for the number of path components of odd order, including isolated vertices. Paths and cycles separately give the exact identity \(2\alpha(Y)=y+p-c\). Since \(c\le y/9\) and \(9c\le e(Y)\), one obtains
\[
4y\le9\alpha(Y)\le9K_3,\qquad e(Y)\ge9(y-2K_3).
\]
The sum of the three largest branch sizes is consequently at most \(\lfloor9K_3/4\rfloor\). Summing all triples for \(d\ge3\) yields \(4M\le3dK_3\). When \(d\ge3\), each edge occurs in \(d-2\) triples, giving also
\[
P_v\ge\frac{1}{d-2}\sum_{|T|=3}
       \max\{0,y_T-K_3,9(y_T-2K_3)\}.
\]
Here \(e(Y_T)\ge y_T-K_3\) follows by deleting one endpoint per edge.

Suppose \(\delta(G)\ge3\). Sum \(4M_v\le3d(v)(a-d(v)+3)\) over all vertices and use \(\sum_v M_v=\sum_v(d(v)^2-d(v))\). This proves
\[
7\sum_v d(v)^2\le(3a+13)\sum_v d(v).
\]
For regular degree \(d\ge3\) it gives \(a\ge\lceil(7d-13)/3\rceil\). For positive order and minimum degree at least three, the same lower bound holds with average degree in place of \(d\), by Cauchy–Schwarz. For arbitrary \(G\), adding \(\sum_{1\le d(v)\le2} d(v)\max(0,a-d(v)-5)\) to the right preserves the second-moment inequality, using \(M_v\le d(v)(q+1)\) at the small degrees.

## Saturated critical edges

Let deleting an edge \(vi\) increase independence and suppose \(W\cup\{v,i\}\) is a resulting independent set of size \(a+1\). Thus \(|W|=a-1\) and every element of \(W\) avoids both endpoints. Let \(L=N(v)\setminus\{i\}\) and \(R=N(i)\setminus\{v\}\). For any \(A\subseteq L\) the set \(\{i\}\cup A\cup(W\setminus N(A))\) is independent in the original graph. Its size forces \(|W\cap N(A)|\ge |A|\). Interchanging the endpoints gives the corresponding right-side Hall inequality. The left and right neighborhoods in \(W\) have intersection of size at least \(|L|+|R|-|W|=d(v)+d(i)-a-1\). Each vertex in the intersection touches exactly one vertex of either side, by four-cycle exclusion, and determines a distinct pentagon through \(vi\). When \(d(v)+d(i)=a+2\), **every critical witness** therefore meets such a pentagon at its vertex opposite the edge. In particular the number of critical edges saturating the degree-sum bound is at most five times the total number of pentagons. The check enumerates all witnesses for every critical edge of every graph tested.

## Sharp local example and exact finite checks

Build a graph on \(v,i_0,i_1,i_2,x_0,\ldots,x_8\). Join \(v\) to each \(i_j\), join \(x_s\) to \(i_{s\bmod3}\), and cyclically join \(x_s\) to \(x_{s+1\bmod9}\). Each pair of branch rows induces a matching, the nine-cycle has no short cycle, and a cycle through \(v\) must use at least five edges. A cycle through one \(i_j\) avoiding \(v\) has length at least five since its branch vertices are spaced three positions apart. A cycle through at least two of the \(i_j\) avoiding \(v\) uses at least three edges between successive such vertices. Thus this graph has girth at least five. The induced sphere at \(v\) is \(C_9\) with independence number four. The ambient independence number is five. To see this, an independent set containing \(v\) has size at most \(1+4\). Without \(v\), use zero, one, two, or three middle vertices \(i_j\). The remaining nine-cycle contributes respectively at most four, three (three disjoint edges remain), three, or zero vertices. Equality is attained with \(v\). Thus \(K_3=4\) and the bound \(4y\le9K_3\) is tight.

The standard-library checker enumerates all 3,776 labelled girth-at-least-five graphs of orders zero through six, tests 22,237 roots and 17,416 branch subsets, and checks the global second moment with its low-degree correction. Its independent pentagon count enumerates rooted length-five walks with distinct vertices. Additional checks on the Petersen graph, dodecahedron, and the thirteen-vertex construction exercise six- and nine-cycle branches and minimum degree three. Run `python3 pentagon_branch_check.py` in this directory to reproduce `pentagon_branch_results.json`. The checks and inequalities constrain the triangle-free case. The remaining power saving in Erdős 159 is open.
