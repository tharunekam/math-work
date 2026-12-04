# A logarithmic multiplicative-rank obstruction for any counterexample

**Theorem.** For each integer \(r\ge0\) there is an explicit \(N(r)\) such that every \(n\)-point subset of a complex multiplicative group \(\Gamma\subseteq\mathbb C^\times\) of rank at most \(r\) has at least \(\lfloor n/2\rfloor\) distinct positive Euclidean distances whenever \(n\ge N(r)\). The group and its torsion may vary with the set. Collinear triples are allowed. The conclusion also applies after any similarity bringing the sites into such a group.

Write
\[
 B=\left\lceil\exp(24^{12}(2r+1))\right\rceil,\quad T=5B,\quad L=2B+20,\quad
 s=\lceil T\log(4T)\rceil,\qquad N(r)=2T\,[s+L s(s+1)] .
\]
In particular \(N(r)\le6T^6\). A hypothetical unbounded sequence violating Erdős 1082(i) must therefore have multiplicative rank at least \(c\log n-O(1)\) under every similarity that avoids an origin site, for an absolute \(c>0\). This necessary condition leaves larger-rank configurations open.

The quantitative input is Evertse–Schlickewei–Schmidt, Theorem 1.1. In a subgroup of \((\mathbb C^\times)^m\) of rank at most \(R\), a linear equation with nonzero coefficients and right-hand side 1 has at most \(\exp((6m)^{3m}(R+1))\) nondegenerate solutions. Nondegeneracy means no nonempty subsum on the left vanishes. Thus \(B\) bounds all our applications with \(2\le m\le4\) and \(R\le2r\). Every group below is a homomorphic image of \(\Gamma^2\) or a subgroup, including maps involving complex conjugation, which is multiplicative. [Evertse, Schlickewei and Schmidt, *Annals of Mathematics* 155 (2002), Theorem 1.1](https://arxiv.org/pdf/math/0409604)

## A distance has at most T ordered tuples

For \(u,v\in\Gamma\) with \(|u-v|^2=d>0\), write
\[
 p=|u|^2,\quad q=|v|^2,\quad z=u\bar v,\qquad p+q-z-\bar z=d.
\]
The tuple \((p,q,z,\bar z)\) is in the image of \(\Gamma^2\), of rank at most \(2r\). Nondegenerate solutions number at most \(B\) by dividing the equation by \(d\). A vanishing subsum must be a pair or triple. For a pair, \(p+q\ne0\), and equality of \(p\) or \(q\) with \(z\) or \(\bar z\) would force \(u=v\). The only possible pair cancellation is \(z+\bar z=0\). Then \(p+q=d\) yields at most \(B\) ordered positive pairs \((p,q)\) by the two-term unit equation. Since \(|z|=\sqrt{pq}\) and \(z\) is pure imaginary, this contributes at most \(2B\) tuples.

A vanishing triple leaves one of \(p,q,-z,-\bar z\) equal to \(d\). If \(-z=d\) or \(-\bar z=d\), both cross terms equal \(d\), and the other three terms cannot sum to zero. For \(p=d\), the relation \(q=z+\bar z\) gives \(u/v+\overline{u/v}=1\). This is a nondegenerate two-term equation in the image of \(\Gamma\) under \(t\mapsto(t,\bar t)\), and yields at most \(B\) values of \(u/v\). Each ratio and the fixed \(p\) determine the tuple. Likewise \(q=d\) gives at most \(B\). Summing the cases bounds all ordered tuples by \(T=5B\).

Within one tuple the radius of the first endpoint is prescribed, and fixing that endpoint determines the other one uniquely from \(z=u\bar v\). This is the necessary distinction between a bounded number of tuples and a potentially large number of physical pairs at a single distance.

## Pairwise palette intersections

For each occupied radius \(R>0\) about zero let \(P_R\) be the internal squared chord palette of its layer. Its elements have the form \(2R^2-R^2(X+X^{-1})\), for \(X\in\Gamma\) of modulus one, since the ratio of two sites on this circle has modulus one. Choose an occupied radius \(R_0\), a site \(a\) there, and another site \(w\) with \(|w|\ne R_0\); being in \(\Gamma\), \(w\ne0\). Let \(Q\) be the squared distances from \(w\) to the \(R_0\) layer. Its values have the form \(R_0^2+|w|^2-\bar w a X-w\bar a X^{-1}\), \(X\in\Gamma\) of modulus one.

We claim every two distinct palettes among \(Q\) and the \(P_R\) have at most \(L\) common values, with one \(P_R\) per distinct radius. Equality of a value gives
\[
 a_1X+a_2X^{-1}+a_3Y+a_4Y^{-1}=c,\qquad |X|=|Y|=1
\]
with all four coefficients nonzero and \(X,Y\in\Gamma\). A bound on such pairs bounds the number of common values. When \(c\ne0\), nondegenerate solutions number at most \(B\): the quadruple \((X,X^{-1},Y,Y^{-1})\) determines \(X,Y\). Vanishing triples each fix one of \(X,Y\) and leave at most two choices for the other, hence at most eight. A vanishing pair in the same variable fixes that variable up to two choices and leaves at most two for the other, giving at most eight across the two types. A vanishing mixed pair identifies one signed power of \(Y\) with a fixed multiple of a signed power of \(X\). Then the remaining two monomials are multiples of the inverse of that power of \(X\). Their sum is a nonzero constant, giving at most one solution for each of the four mixed pair types. Altogether there are at most \(B+20\) pairs.

Two different internal palettes have distinct constants \(2R^2\); thus \(c=0\) only needs treatment for a pin and an internal radius \(R\), when \(2R^2=R_0^2+|w|^2\). Here the first two coefficients have magnitude \(R_0|w|\), and the other two have magnitude \(R^2\). They are unequal by strict AM–GM since \(R_0\ne|w|\). Any proper vanishing subsum of a four-term zero sum must be a pair with complementary pair. A mixed pair cannot vanish by the unequal magnitudes and unit-modulus parameters. Cancellation within both variable pairs gives at most four possible \((X,Y)\). If there is no proper zero subsum, divide the first three terms by the negative fourth term to form a nondegenerate three-term equation in \((XY,X^{-1}Y,Y^2)\). This is an image of rank at most \(2r\), with at most two antecedent pairs per tuple (\(Y^2\) and \(XY\) are fixed). Thus there are at most \(2B+4\) pairs. Our \(L=2B+20\) bounds both cases.

## Only boundedly many layers are needed

Let \(D\) denote the number of distinct positive distances and suppose \(D<\lfloor n/2\rfloor\). Order the nonempty layers by decreasing sizes \(k_1,\ldots,k_g\), and define \(m_j=\sum_{i>j}k_i\). The \(m_j(n-1)\) ordered pairs starting in this tail have one of at most \(D\) distances. For each of at most \(T\) tuples at each distance, either the prescribed first radius lies outside the tail or there are at most \(k_{j+1}\) choices for the first vertex. Therefore, for \(j<g\),
\[
 m_j(n-1)\le D T k_{j+1},\qquad m_j\le T k_{j+1}.
\]
In particular \(n\le T k_1\), and \(m_{j+1}\le(1-1/T)m_j\). Retain the largest \(h=\min(g,s)\) layers. Their omitted tail is zero if \(g\le s\), and otherwise
\[
 m_h\le e^{-s/T}n\le n/(4T)\le k_1/4.
\]

If \(g=1\), all sites lie on a circle, and a circle about any one vertex meets the original circle in at most two other sites per length. Thus \(D\ge\lfloor n/2\rfloor\). Otherwise use the radius of the largest layer as \(R_0\) and take any site of a different radius for the pin. For each retained layer \(i\), the same circle intersection argument gives at least \(\lfloor k_i/2\rfloor\) internal distances. The pin sees at least \(\lceil k_1/2\rceil\) distances on the largest layer. Pairwise intersections of the \(h+1\) palettes have size at most \(L\). Inclusion–exclusion truncated at pairs gives
\[
 2D\ge n-m_h-h+k_1-Lh(h+1)
    \ge n+\tfrac34 k_1-s-Ls(s+1).
\]
For \(n\ge N(r)\) one has \(k_1\ge n/T\ge2[s+Ls(s+1)]\), a contradiction. Finally \(L\le T\), \(s\le T^2\), and direct substitution gives \(N(r)\le6T^6\). As \(T\le10\exp(24^{12}(2r+1))\), \(n<N(r)\) gives the claimed logarithmic rank necessity.

This result works for unboundedly many radii and arbitrary angular positions in the given group. It imposes a multiplicative rank restriction on point coordinates, not merely a bound on the degree of a number field containing them. It does not assert that every low-distance set has coordinates in bounded rank.
