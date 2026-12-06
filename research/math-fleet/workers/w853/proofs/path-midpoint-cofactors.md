# Exact all-orders midpoint cofactor identity

For \(n\ge3\) put \(D_{ij}=|i-j|\), \(C_{ij}=\operatorname{per}D_{\widehat i,\widehat j}\), and \(F_d=\sum_{i<n-d}C_{i,i+d}\). Fix \(a,b=a+1,c=a+2\), set \(E=[0,n-1]\setminus\{a,b,c\}\), \(X=\operatorname{diag}(x_i:i\in E)\), \(H=\det(I-XD_E)\), and \(x_E=\prod_{i\in E}x_i\). Then
\[
           C_{ab}+C_{bc}-2C_{ac}=2[x_E]H^{-2}\ge0 .
\]
Consequently
\[
 F_1-F_2=\tfrac12(C_{0,1}+C_{n-2,n-1})
                 +\sum_{a=0}^{n-3}[x_{E_a}]\det(I-XD_{E_a})^{-2}>0 .
\]
The endpoint cofactors are positive: after deleting one row and a distinct column the remaining complete bipartite support minus the surviving diagonal has a perfect matching. This result compares the linear cofactors. In particular the actual permanent has strictly positive derivative at the start of the segment exchanging bands 1 and 2. A positive endpoint gain does not follow from this derivative alone.

## Eliminating the midpoint

For \(x,y,u,v\) in \(\{a,c\}\), let \(P_{xy,uv}\) be the permanent with the exterior rows and columns retained and with two additional row locations \(x,y\) and two column locations \(u,v\). These are independent slots, even if locations are repeated. Write \(P_{c,a}\) similarly. Away from the middle entry, the middle row or column is exactly the average of the two endpoint rows or columns, including when tested at either endpoint. Replacing the middle location on both sides simultaneously by this average changes its own entry from zero to one. Multilinearity in rows and columns therefore gives
\[
\begin{aligned}
 C_{ab}&=(P_{ac,ac}+P_{cc,ac})/2,\\
 C_{bc}&=(P_{ac,aa}+P_{ac,ac})/2,\\
 C_{ac}&=(P_{ac,aa}+P_{ac,ac}+P_{cc,aa}+P_{cc,ac})/4-P_{c,a}.
\end{aligned}
\]
The desired linear combination becomes \((P_{ac,ac}-P_{cc,aa})/2+2P_{c,a}\).

## Eliminating the exterior

Let \(L=\{a,c\}\) and define a symmetric matrix of formal power series
\[
       K=D_{LL}+D_{LE}(I-XD_E)^{-1}X D_{EL}.
\]
Its \(uv\) entry enumerates directed paths from \(u\) to \(v\) through the exterior, with a site variable for every exterior visit. The formal series \(H^{-1}\) enumerates multisets of directed cycles on the exterior; at squarefree coefficients it is the usual disjoint-cycle expansion of MacMahon's master theorem. In a matching with the added row and column slots, its components on the exterior form cycles and paths from an added row to an added column. Extracting \(x_E\) forces exactly one visit to every exterior site. Hence the three permanents below are
\[
\begin{aligned}
 P_{ac,ac}&=[x_E]H^{-1}(K_{aa}K_{cc}+K_{ac}^2),\\
 P_{cc,aa}&=[x_E]H^{-1}\,2K_{ac}^2,\qquad
 P_{c,a}=[x_E]H^{-1}K_{ac}.
\end{aligned}
\]
It remains to prove \(H(\det K+4K_{ac})=4\).

For \(S=\{s_1<\cdots<s_k\}\), \(k\ge2\), write \(q(S)=2^{k-2}(s_k-s_1)\prod_{j<k}(s_{j+1}-s_j)\). The path distance determinant is \((-1)^{k-1}q(S)\), and for distinct \(u,v\) its inverse entry is \(1/(2|u-v|)\) for each of the following properties that holds: \(u,v\) are consecutive in \(S\); \(u,v\) are the two endpoints of \(S\). The formulas follow by elementary row/column differences, as detailed in path-block-derivative.md (945d619d487c43073efb23901d4796dfbaf9e06c).

By the block determinant identity, adjoining local site variables \(x_a,x_c\) gives \(H\det(I-\operatorname{diag}(x_a,x_c)K)\). Its \(x_a x_c\) coefficient implies
\[
        -H\det K = \sum_{T\subseteq E} q(T\cup L)x_T .
\]
Temporarily vary both entries \(D_{ac},D_{ca}\) by the same parameter. On the left \(H\) is unchanged and the two off-diagonal entries of \(K\) each change by that parameter. Logarithmic differentiation of each nonzero determinant on the right, at parameter zero, yields
\[
          H K_{ac}=\sum_{T\subseteq E} q(T\cup L)(D_{T\cup L}^{-1})_{ac}x_T .
\]
There is no exterior site between \(a\) and \(c\). Thus they are always consecutive in \(T\cup L\), and are the two extremes exactly for \(T=\varnothing\). Their distance is two. The inverse entry is \(1/4\) for every nonempty \(T\) and \(1/2\) for the empty \(T\). Since \(q(L)=4\), subtracting the two polynomials gives the claimed constant \(4\). Coefficient extraction now proves the local identity.

Finally \(H=1-\sum_{T\subseteq E,\ |T|\ge2}q(T)x_T\), so all coefficients of \(H^{-2}\) are nonnegative. The local equality has been independently compared with the direct marked-edge matching recurrence at every consecutive triple for \(3\le n\le14\). Its two sides vanish when \(n=4\), and are strictly positive in the other tested orders. In general \(E=\varnothing\) gives coefficient one, \(|E|=1\) gives zero and \(|E|\ge2\) gives a positive contribution from the single block \(E\). The global strictness also follows from the positive two endpoint cofactors.
