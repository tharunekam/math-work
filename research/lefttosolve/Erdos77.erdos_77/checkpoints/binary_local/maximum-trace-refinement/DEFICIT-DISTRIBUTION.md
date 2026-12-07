# Distribution of mixed row deficits across a critical graph

Orient the red color to be the common degree majority at a critical scale with \(m=N-1>8D\), where \(D=\max M_{uv}\). Write \(Q_u=\sum_{v\ne u}(D-M_{uv})\) and define
\[
A(B)=\{u:D+Q_u\le B\}.
\]
A fixed labeling of the two colors can equivalently give the transposed statement about columns.

For each nonempty \(S\subseteq A(B)\), the principal-block deficit satisfies \(\Gamma_S\le |S|(B-D)\). The subset second-moment calculation uses only rows indexed in \(S\), so \(S\) contains a red vertex with at least \((17/20)|S|-(1+\sqrt B)\) red neighbors in \(S\). Starting the clique construction from \(A(B)\), instead of all \(N\) vertices, proves the exact distributional inequality
\[
|A(B)|(17/20)^k\le k(1+\sqrt B)
\]
whenever \(G\) has no red \(K_{k+1}\), \(N\ge301\), and \(m>8D\). When \(B<D\), the set is empty.

In the critical order \(N=R_{k+1}-1\), Erdős's first-moment lower bound gives \(k\le2\log_2N+3\). Thus \(|A(N^{1+\eta})|=O(kN^{(1+\eta)/2-2\log_2(17/20)})=o(N)\) for every fixed \(\eta<1+4\log_2(17/20)=0.06213898545\ldots\), with \(\eta\ge0\). For each such positive \(\eta\), all but \(o(N)\) vertices at these scales have a superlinear shortfall \(Q_u>N^{1+\eta}-D\).

There is also a finite statement about every rank in the ordered list of \(C_u=D+Q_u\). If \(C_{(j)}\) is the \(j\)-th smallest, then
\[
C_{(j)}\ge\bigl(\max\{0,j(17/20)^k/k-1\}\bigr)^2.
\]
Summing this inequality bounds the unweighted aggregate shortfall
\(\sum_u Q_u=NmD-\sum_u d_u(m-d_u)\). For example, applying it to the top half and using the first-moment growth gives a lower bound of order \(N^{2.06213898545\ldots}/(\log N)^2\) for the aggregate along any unbounded sequence of high jumps.

For a readily checked integer sufficient condition for fewer than \(N/J\) low-deficit vertices with \(C_u\le N\), use
\[
(2J)^2\, k^2\,20^{2k}<2^{\lfloor(k-2)/2\rfloor}17^{2k}.
\]
For \(J=2\) the last failing even and odd indices are 778 and 797. For \(J=4\) they are 850 and 869. These statements can be checked by testing both parities through the displayed thresholds and using the positive two-step growth of \(2^{\lfloor(k-2)/2\rfloor}17^{2k}/(k^2 20^{2k})\), whose one-step factor along a parity is \(2(17/20)^4 (k/(k+2))^2>1\) at all \(k\ge724\). Their separate native Lean audit remains pending. The original \(J=1\) threshold at \(k\ge724\) already has its own kernel receipt.
