# Signed relative chains of a simplex

Let \(V=\{0,\ldots,m-1\}\) have its increasing order. Write \(A=K\cup\{\varnothing\}\), since the registered simplicial-complex predicate stores only nonempty faces. Its augmented Alexander dual is the family of \(T\subseteq V\) for which \(V\setminus T\notin A\). The complement of a \(q\)-vertex primal face has \(m-q\) vertices.

## Orientation

For a face \(S\), put \(w(S)=(-1)^{\sum_{u\in S}u}\). The sign of the permutation that concatenates sorted \(S\) with its sorted complement is \(w(S)(-1)^{q(q-1)/2}\). Indeed, as the \(i\)-th vertex of sorted \(S\) passes the vertices of its complement, it crosses \(u_i-i\) of them, with \(i\) counted from zero. This is the degree normalization of the signed complement in the elementary chain proof of combinatorial Alexander duality. [Björner and Tancer](https://arxiv.org/abs/0710.1172)

If \(v\notin S\), the vertices less than \(v\) partition between \(S\) and \(V\setminus S\). Therefore the product of their two incidence signs is \((-1)^v\), which also equals \(w(S\cup\{v\})/w(S)\). The identity
\[
w(S)\operatorname{sgn}(S\cup\{v\},v)
=\operatorname{sgn}(V\setminus S,v)w(S\cup\{v\})
\]
holds without an additional degree sign. Multiplying each term by the corresponding primal coefficient proves that signed complement carries the registered boundary to the augmented coboundary.

## Fixed degree and the quotient

The ambient coefficient module is the group of integer functions on \(q\)-vertex faces. Restrict a function to the faces outside \(A\), multiply by \(w(S)\), and index the resulting coordinates by \(T=V\setminus S\). The kernel consists exactly of functions supported in \(A\). Every dual cochain \(g\) has a preimage obtained by putting \(w(S)g(V\setminus S)\) at each surviving \(S\) and zero elsewhere. The first isomorphism theorem gives the integral *linear* equivalence of the actual quotient with the space of dual cochains. Equality of quotient classes is equality on all surviving simplex coordinates.

For a dual face \(T\), every \(T\setminus\{v\}\) is still dual. Otherwise \(T^c\cup\{v\}\in A\), which by downward closure forces \(T^c\in A\). Consequently zero-extending cochains to the ambient coordinate space retains every term needed to evaluate coboundary at \(T\). The coordinate identity identifies the transported differential with the actual canonical boundary of each primal representative.

At \(q=0\), the sole primal coordinate is on the empty face, which is in \(A\). Thus the relative group is zero. At \(q=m\), a surviving full simplex matches the dual empty simplex. A full simplex in \(A\) makes both these coordinate modules zero. These statements also describe \(m=0\).

The independent W112 fleet reviewer checked the normalization, kernel, downward-closure argument, representative computation and both endpoints at source commit `b8d9f2f77c80506139c2cf93dc7ee2fd6209665e`. The numerical check agreed on all 20,481 single-insertion incidences for \(0\leq m\leq 11\), and on 1,409 relative boundary coefficients across all 193 augmented downward-closed families for \(1\leq m\leq4\). These checks accompany the pinned Lean verification.
