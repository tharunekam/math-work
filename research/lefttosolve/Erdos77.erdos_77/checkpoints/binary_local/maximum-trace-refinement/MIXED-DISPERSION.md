# The gap below equality in the mixed-density bound

Let a red–blue complete graph have \(N\ge2\) vertices, let \(m=N-1\), and let \(M_{uv}=|N_R(u)\cap N_B(v)|\le D\). Write \(d_u\) for the red degree and \(b_u\) for the blue degree. Define the integer deficit
\[
\Delta=N^2mD-\Big(\sum_u d_u\Big)\Big(\sum_u b_u\Big).
\]
The exact weighted identity expresses this as a sum of terms \((N+d_u-d_v)(D-M_{uv})\) over off-diagonal ordered pairs.

For each unordered pair \(u,v\), put \(t=|d_u-d_v|\). The reversal identity gives \(t=|M_{uv}-M_{vu}|\), with the larger mixed count in the orientation with the larger red degree first. Hence the two deficit terms from the pair total
\[
t(N-t)+2N\bigl(D-\max(M_{uv},M_{vu})\bigr).
\]
This equality separates the loss due to unequal degrees from the common slack on both orientations. It also yields an inverse estimate. Each pair of different degrees contributes at least \(N-1\), because \(t(N-t)-(N-1)=(t-1)(N-t-1)\) for \(1\le t\le N-1\).

If the graph is irregular, fix any nontrivial red degree class of cardinality \(s\). The \(s(N-s)\) crossing pairs all have different degrees, and \(s(N-s)\ge N-1\). Consequently \(\Delta\ge(N-1)^2\).

If the graph is red regular of degree \(d\), every blue degree is \(m-d\) and the exact product formula gives \(\Delta=N^2(mD-d(m-d))\). Thus either \(\Delta=0\) or \(\Delta\ge N^2\). Combining these cases gives a uniform discrete rigidity statement: if \(\Delta<(N-1)^2\), then \(\Delta=0\), all off-diagonal mixed counts equal \(D\), and the red graph has strongly regular parameters \((N,d,d-D-1,d-D)\) with the usual truncated convention in a degenerate color.

The new census checks the paired identity, both threshold gaps, and the regular divisibility on all 2,131,018 labeled graphs of orders 2 through 7. The Petersen model separately shows exact saturation with unequal red and blue degrees at order 10. The graph generalization and the asymptotic Ramsey parent have distinct proof obligations.
