# One-point suspensions of closed independent facet families

For every \(k\ge4\), there is a closed family of \(8k-9\) distinct \(k\)-sets on \(k+4\) vertices with independent binary boundaries. Its ternary boundaries have nullity one. There is also an integral-acyclic complex on \(k+4\) vertices whose \(9k-13\) top \(k\)-faces have no free ridge and have a physical full-column unit minor. These examples give upper bounds on the least number of facets obstructing a free-ridge argument. The [lower bound](ClosedUniformLayers.md) is \(4k-3\). The nonprimitive family does not meet the acyclicity hypothesis, and the acyclic family has an integral unit minor.

## Literal row construction

Fix a vertex \(v\) in a pure family, and replace it by an ordered simplex \(U\) of \(t\ge1\) vertices. Replace each old facet \(v*L\) by \(U*L\). Replace each facet \(F\) avoiding \(v\) by the \(t\) facets \((U-i)*F\), one per \(i\in U\). All these sets have old size plus \(t-1\). If \(e\) facets avoided \(v\), the count increases by \((t-1)e\).

There are three types of occupied ridge. One containing all of \(U\) inherits the valence of an old ridge through \(v\). One missing precisely \(i\) from \(U\) has the form \((U-i)*g\) for an old ridge \(g\) avoiding \(v\). It has one coface for each old coface of \(g\), including \(v*g\) when present. A remaining ridge has the form \((U-\{i,j\})*F\) for an old facet \(F\) avoiding \(v\) and has exactly two cofaces. Thus closedness is preserved.

For each \(F\) of the latter kind, choose the \(t-1\) available rows with \(\{i,j\}=\{0,j\}\), where \(0\) is a chosen vertex of \(U\). Their coefficients on the \(t\) lifted copies of \(F\), after orientation changes, are the incidence rows of a star tree on those copies. Its surviving chain generator is \((\partial U)*F\). These row blocks use disjoint column sets, and their incidence on every other facet is zero. Eliminate the \(t-1\) unit pivots per block. Retain one row \(U*(g-v)\) for an old ridge \(g\) containing \(v\), and one row \((U-0)*g\) for every old ridge \(g\) avoiding \(v\). If \(t=1\) there are no preliminary pivots.

The induced matrix on those rows is the old physical boundary up to row and column signs. Orient \(v\) first and put \(U\) first in the new order. The two formulas are
\[
 \partial(U*L)=(\partial U)*L+(-1)^t U*\partial L,\qquad
 \partial((\partial U)*F)=(-1)^{t-1}(\partial U)*\partial F .
\]
All rows within each duplicate class now give the same equation up to sign. Consequently the top kernel is preserved over every field. Moreover an old selected square minor lifts to an actual square with the same absolute determinant after selecting the preliminary star rows for all duplicated columns and the prescribed lifts of the original rows, when the old selected minor used all columns. The elimination only computes that literal submatrix's determinant.

For \(t=2\) this construction is the simplicial one-point suspension. Subdividing the two-copy edge at a vertex labeled \(v\) gives the ordinary suspension of the old complex: the facets through the edge split into the two suspension facets over \(v*L\), and the old facets avoiding \(v\) already occur on both sides. Thus the underlying space is a suspension. Iterating one-point suspension at a copy gives precisely the \(t\)-copy construction (the allowed subsets of the copy simplex on an old facet avoiding \(v\) are its proper faces). Integral reduced homology shifts by \(t-1\).

## Two explicit infinite families

Take the first and third records in the [complete 23-tetrahedron census](https://github.com/tharunekam/math-work/blob/35e505a8/research/lefttosolve/mo-364725/stellar-coarse/cores23.jsonl), with the split vertex labeled zero. Fifteen facets contain it in the first record and fourteen in the third. The first record has ternary nullity one and binary nullity zero. The third has an integral-acyclic closure and determinant \(-1\) on its specified rows. Taking \(t=k-3\) proves both formulas. The replay reconstructs every signed incidence for \(k=4,5,6,8,11\), checks minimum ridge degree and ranks at two and three, and computes the claimed positive-case unit by exact integer elimination. [Standard-library verifier](onepoint_replay.py) · [Observed output](onepoint_receipt.jsonl)
