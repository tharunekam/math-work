# A small positive triple overlap is allowed at the six marked points

Let \(G\) be a finite maximal triangle-free graph with positive vertex capacities of total one. Choose any actual induced cycle on six vertices and define
\[
        a=(1/3-\delta(G))_+,\qquad
        \kappa=w(N(E_0)\cap N(E_1)\cap N(E_2))
              +w(N(O_0)\cap N(O_1)\cap N(O_2)).
\]
The even and odd landmarks are labeled around the cycle. If \(3a+2\kappa\le10^{-320}\), the graph has a physical half of unordered edge mass at most \(1/50\). For an ordinary graph this gives an integral floor half. Only the combined measured triple overlap is restricted; physical vertices may see three landmarks, and the weights of the six individual marks may be arbitrarily small.

Indeed the only independent triples of cycle landmarks are its two parities. No vertex sees more than three. The usual nine normal pair types remain; declare the masses \(t_E,t_O\) seeing the entire even or odd triple, respectively, exceptional, along with singleton and empty types. Write \(e_j=d(j)-(1/3-a)\ge0,\ q_j\) for each singleton and \(z\) for the empty type. Then
\[
             \sum_j(e_j+q_j)+2z=6a+\kappa.
\]
In particular the combined mass of exceptions is at most \(6a+2\kappa\). When reconstructing the nine pair masses, the signed degree errors are now \(b_j=e_j-q_j-t_{\operatorname{parity}(j)}\). Their total absolute value is at most \(6a+4\kappa\). If the two normal outer masses at phase \(i\) are \(A_i,B_i\), and \(t_i=(A_i+B_i)/2,\ U_i=t_i+1/3-\sum_jt_j\), subtraction and addition of the same six incidence rows give
\[
 |A_i-B_i|\le\tfrac12\sum |b_j|,\qquad
   X_i-U_i=(b_{E_i}+b_{O_i})/2-a .
\]
The complete signed mass vector (zero on all exceptional types) therefore has \(L^1\)-distance from the physical capacities at most \(21a+10\kappa\). Its individual \(U_i\) are at least \(-(6a+2\kappa)\). Putting \(\sigma=3a+2\kappa\) makes these at most \(7\sigma\) and at least \(-2\sigma\), respectively. Also \(a\le\sigma/3\).

Each \(X_i\) is inhabited: a common neighbor of the nonadjacent opposite landmarks \(E_i,O_i\) sees exactly this pair; it cannot belong to either triple type. The outer classes still contain their actual cycle landmarks. The positive smoothing at [the explicit tight-six theorem](Explicit-tight-six-subthreshold.md) therefore works unchanged with \(\epsilon=\sigma\). All subsequent geometric and capacity steps see zero exceptional mass and preserve a degree bound for **every** original vertex. The only place where a common neighbor outside the nine normal classes is used concerns an outer matching endpoint of type \(A_i\) and its nonadjacent opposing even landmark \(E_i\), or the parity-swapped version. Such a common neighbor cannot see either other even: the endpoint is adjacent to both of them. It sees \(E_i\), so cannot belong to the odd triple either. Its type must therefore be the original \(X_i\) or the true singleton \(\{E_i\}\). This is exactly the alternative needed by the rounded selectors, including their isolated-endpoint case. All other arguments take place on the positive normal support or only use original minimum degree. Returning a cyclic edit to the true graph costs at most the maintained total variation, inclusive of both new triple types. The proven quantitative comparison now supplies the half. At \(\sigma=0\) the original closed-degree argument applies with no exceptions.

This result concerns an induced cycle with small triple overlap. A general irregular six-mark obstruction may start with missing cycle edges; its near-regular pair marginals do not by themselves give this hypothesis.
