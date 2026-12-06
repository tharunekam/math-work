# A Mahler-measure budget for signed mixed-radix partition factors

Let \(C(X)=\prod_{w=1}^9 F_w(X^w)=\sum c_nX^n\) be flat, where the constant coefficients are one and every coefficient of every \(F_w\) is a sign. Suppose a collection of row prefixes factors as finite digit blocks. More precisely, for each chosen row take positional place values \(B_{w,0}=1,\ B_{w,j+1}=b_{w,j}B_{w,j}\) with integer \(b_{w,j}\ge2\), and normalized Littlewood digit polynomials \(A_{w,j}\) of degree \(b_{w,j}-1\). The sign at a row index is the product of its digit signs on these positions times an arbitrary sign that depends only on the remaining higher digits. Complete mixed-radix rows working in different bases are included.

For any such finite collection put \(Q=\prod_{w,j}A_{w,j}(X^{wB_{w,j}})\) and \(D=\deg Q=\sum_w w(B_{w,k_w}-1)\), where \(k_w\) counts positions chosen from row \(w\). Then for \(0<r<1\)
\[
       M(Q)^2\ \le\ r^{-2D}\sum_{n\ge0}p_n r^{2n},
       \qquad
       p_n=[X^n]\prod_{w=1}^9(1-X^w)^{-1}\bmod2\ \in\{0,1\}.
\]
In particular, for \(D>0\),
\[
 \prod_{w,j}M(A_{w,j})=M(Q)
 \ \le\sqrt{(D+1)(1+1/D)^D}<\sqrt{e(D+1)}.
\]

**Proof.** Splitting off the low digits gives \(C=QG\) where \(G\) is analytic on the unit disk and \(G(0)=1\). Jensen's formula gives a nonnegative circle mean for \(\log|G|\). For each zero of the polynomial \(Q\), the difference between the unit-circle and radius-\(r\) means is at most \(-\log r\), by the one-zero formula \(\int_0^{2\pi}\log|re^{it}-a|\,dt/(2\pi)=\log\max(r,|a|)\). Thus
\[
 \log M(Q)\le -D\log r+\int\log|C(re^{it})|\,dt/(2\pi)
      \le -D\log r+\tfrac12\log\sum_{n\ge0}|c_n|^2r^{2n}.
\]
At flatness, \(|c_n|^2=p_n\). Substituting \(\sum r^{2n}=1/(1-r^2)\) for an upper bound and choosing \(r^2=D/(D+1)\) gives the simpler expression. Mahler measure is multiplicative and is unchanged by substituting a positive integral power.

**Stationary consequence.** If row \(w\) uses a fixed radix \(b_w\) and the same digit polynomial \(A_w\) at every place, necessarily
\[
                  \sum_{w=1}^9\frac{\log M(A_w)}{\log b_w}\le\tfrac12 .
\]
Indeed choose \(k_w=\lfloor\log H/\log b_w\rfloor\), so \(D=O(H)\), and divide the finite estimate by \(\log H\). The bases need not agree. Cyclotomic blocks have measure one and can satisfy the inequality. This permits their separate examination by arithmetic tests.
