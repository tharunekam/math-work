# A bound on the number of additional top simplices, in every dimension

Let \(X\) be a registered integral-acyclic \(n\)-complex on \(m\) vertices and put \(k=m-n\). Write \(f_n(X)\) for its number of \(n\)-simplices and
\[
 r=\binom{m-1}{n}-f_n(X).
\]
This is exactly the number of additional top simplices any successful completion must use. For \(k\ge3\), every such input with \(r\le 2k+1\) has an integral-acyclic completion on its original vertices, regardless of its old lower skeleton. At \(k=4\) the bound improves to \(r\le24\) by the physical tetrahedral census. The general bound below is elementary and does not use that enumeration. The smaller codimensions are covered by canonical R2.

## Reduction to an actual row projection

Use W01's all-degree Alexander dual transfer. On the original ground set let \(A=X^*\) and \(d=k-2\). It is integral-acyclic and contains the complete \((d-1)\)-skeleton, since \(X\) has dimension \(n\). The \(d\)-faces of \(A\) are the complements of \((n+1)\)-sets that are not old top faces. Thus
\[
 |A_d|=\binom{m}{d+1}-f_n(X),\qquad
 \operatorname{rank}Z_d(A)=|A_d|-\binom{m-1}{d}
 =\binom{m-1}{n}-f_n(X)=r .
\]
Here the augmented \((d-1)\)-cycles in the full lower skeleton have rank \(\binom{m-1}{d}\), by the simplex cone basis and exactness. Acyclicity makes them exactly the image of the \(d\)-boundary in \(A\).

Let \(M=\partial_{d+1}(A)\) in its literal oriented \(d\)-face coordinates. Its columns are indexed by \(k\)-sets; each has its \(k\) distinct codimension-one entries, all signed units. Its image is the entire cycle lattice \(Z_d(A)\), a primitive sublattice of \(\mathbb Z^{A_d}\). Its binary, ternary and rational ranks therefore all equal \(r\). This also applies when \(A\) has faces above degree \(d+1\), or no such faces. A unit \(r\)-square submatrix selects rows \(Q\) giving an integral isomorphism \(Z_d(A)\to\mathbb Z^Q\). Indeed its selected columns already map onto those coordinates, and the two free groups have equal rank. Delete exactly \(Q\) from the \(d\)-skeleton, retaining every lower face. The augmented exact sequence of the pair makes the result \(T\) an integral-acyclic spanning \(d\)-tree. Its Alexander dual contains \(X\), has a full \((n-1)\)-skeleton and has dimension \(n\) because it contains an old top face. This argument only asks for a full-*rank* minor of the potentially rectangular and column-dependent \(M\). [W01's original all-degree transfer](https://github.com/tharunekam/math-work/blob/cd97f75976c0a8368f0ecf97e35b75cd25c3a37f/research/math-fleet/workers/w01/runs/20261203-9b970b7031c0-mo364725/resume-2316/signed-basis/SIMPLICIAL-TRANSFER.md)

## Closed binary-independent uniform families

A nonempty collection \(F\) of distinct \(k\)-sets is closed here if each of its occupied \((k-1)\)-sets occurs at least twice. Suppose its oriented columns, reduced modulo two, are independent. Their sum is nonzero, so some occupied ridge \(R\) has odd valence \(q\ge3\). Its cofaces are \(R+v_i\) for distinct \(v_i\), \(1\le i\le q\). For each \(x\in R\), each \((R-x)+v_i\) needs a coface other than \(R+v_i\). Such a coface must be \((R-x)+\{v_i,w\}\) with \(w\notin R\cup\{v_i\}\). It fulfills at most two of the \(q\) requests for \(x\), and fulfills no request for another \(y\in R\), since it misses exactly \(x\) from \(R\). Consequently
\[
 |F|\ \ge\ q+(k-1)\lceil q/2\rceil\ \ge\ 2k+1.
\]

At equality one must have \(q=3\), precisely two new cofaces for each \(x\), and no others. Represent these two cofaces by edges on their outside vertices. They cover \(v_1,v_2,v_3\). An endpoint \(w\) outside those three would have to lie on both edges: \((R-x)+w\) needs a second coface, and \(R+w\) is absent. The two edges would then cover at most two \(v_i\). Hence at each \(x\) the two edges form a path on the three distinguished vertices.

The edge sets are the same at all \(x\). If a pair \(\{v_i,v_j\}\) occurs at \(x\), deleting any other \(y\in R\) from that coface gives a ridge that must be covered again. Its only possible other coface is \((R-y)+\{v_i,v_j\}\), by the complete equality list and the two visible outside vertices. Thus for a fixed edge of the path, both \(R+v_i,R+v_j\) and every \((R-x)+\{v_i,v_j\}\) occur. These are exactly the faces in the boundary of \(R\cup\{v_i,v_j\}\), giving a nonzero binary dependence. This contradiction excludes equality.

Every binary-independent family of at most \(2k+1\) columns therefore has a free row in each nonempty subfamily. Successively remove the corresponding column and row; on the chosen rows the top columns form a triangular unit matrix. Apply this to any binary column basis of \(M\). This proves the general claim, including rank zero by the empty determinant.

## Codimension four and arbitrary numbers of dual tetrahedra

At \(k=4\), columns are genuine signed tetrahedra. The complete physical census proves two facts. An independent binary tetrahedron family of at most 22 columns always peels to zero. A binary-independent family of at most 24 columns has either a physical full-column unit or an explicit ternary dependence on a closed core. The latter follows by first dropping any free row. [23-column census](https://github.com/tharunekam/math-work/blob/35e505a8/research/lefttosolve/mo-364725/stellar-coarse/FIRST-CLOSED-CORES.md) · [24-column census](https://github.com/tharunekam/math-work/blob/8487946be4e1d82a26e7d84d67753fc435add9c1/research/lefttosolve/mo-364725/stellar-coarse/PRIMITIVE-THROUGH-24.md)

The W112 census worker supplied the following basis exchange to use these facts when \(M\) has additional dependent columns. Choose a binary basis \(C\) of rank \(r\le24\). If its ternary rank is deficient, every nonzero ternary dependence of \(C\) has support of at least 23, since the support itself is closed and binary-independent. Choose a column \(c\) of \(M\) outside the ternary span of \(C\), using the primitive full image. In its unique binary expansion on \(C\), some coefficient on the ternary dependence support is nonzero. Otherwise \(c\) would be zero or the unique basis column outside that support, as \(r\le24\). Distinct physical tetrahedra have different nonzero binary boundaries and hence neither alternative is possible. Replace this basis column by \(c\). Binary independence is preserved. Removing a column involved in the ternary dependence preserves the old ternary span, so adjoining \(c\) raises its rank. Iteration gives a basis simultaneously independent over both fields. The physical census now gives a full-rank integral unit minor of \(M\).

It follows that **every original input of codimension four whose completion needs at most 24 new top simplices extends integrally**. Equivalently it suffices that \(f_n(X)\ge\binom{m-1}{3}-24\). Another sufficient numerical condition is at most 24 absent \(n\)-element ridges, since those are exactly the columns of \(M\). No bound on \(\dim A\), no independence of the complete set of tetrahedra, and no completeness of the original lower skeleton occurred in the argument.

This is a mathematical proof using the separately certified small-core classification for the last threshold. The unrestricted registered theorem remains open.
