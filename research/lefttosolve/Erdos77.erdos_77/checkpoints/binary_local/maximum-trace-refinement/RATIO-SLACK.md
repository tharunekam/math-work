# How mixed deficits subtract from the Ramsey ratio bound

Let $N=m+1$ be the order of a red–blue graph with each opposite-color neighborhood intersection $M_{uv}$ of size at most $D$. Let $Q_u=\sum_{v\ne u}(D-M_{uv})$. Assume every red degree $d_u$ and every blue degree $b_u$ is at most $qD$, with $q\ge1$. Counting red–blue two-step walks by their central vertices gives $\sum_u Q_u=NmD-\sum_ud_ub_u$. Since $d_u+b_u=m$, the identity
\[
(qD-d_u)(qD-b_u)=(qD)^2-qDm+d_ub_u
\]
now gives
\[
ND\bigl(q^2D-(q-1)m\bigr)=\sum_uQ_u+\sum_u(qD-d_u)(qD-b_u).
\]

A tail estimate gives an explicit strict bound. If fewer than $N/J$ vertices have $Q_u\le K$, then $\sum Q_u>(1-1/J)N(K+1)$, hence
\[
(J-1)(K+1)+JD(q-1)m < JDq^2D.
\]
The right side of the original ratio inequality thus has a subtractive correction controlled by the distribution of deficits. The source states this inequality without truncated subtraction.

For a Ramsey-critical order, take $D=R_k-1$ and $m=R_{k+1}-2$. The checked maximum-clique argument gives $q=34$ at every $k\ge256$. At eightfold jumps the quantile estimate gives $\sum Q_u=\Omega(N^{2+\eta_*}/(\log N)^2)$ with $\eta_*=1+4\log_2(17/20)$. Combining the two statements forces $q^2D-(q-1)m=\Omega(N^{\eta_*}/(\log N)^2)$ there. At the other indices, $m\le8D$ gives a linear surplus for $q=34$. The quantitative asymptotic implication uses the separately documented quantile argument. The underlying finite quantities and the nonnegative decomposition can be checked by whole-number arithmetic.

The census checks 68,224 concrete degree ceilings over 34,122 graphs, including every labelled graph of orders 2–6, and 1,334,536 strict quantile inequalities. It records twelve cases of exact equality under the inspected ceilings.
