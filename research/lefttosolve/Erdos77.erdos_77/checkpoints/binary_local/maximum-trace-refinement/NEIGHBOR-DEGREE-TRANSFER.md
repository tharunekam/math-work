# Mixed row shortfall forces red neighbors with small blue degree

Let $G$ be the graph of red edges on $N$ vertices and let $m=N-1$. Fix a common upper bound $D$ for the mixed counts $M_{uv}=|N_R(u)\cap N_B(v)|$. Write $d_u$ and $b_u=m-d_u$ for the red and blue degrees and $Q_u=\sum_{v\ne u}(D-M_{uv})$. For any integer $\beta\ge\max_x b_x$ there is an exact identity
\[
Q_u+d_u\beta=mD+\sum_{x\in N_R(u)}(\beta-b_x).
\]
Indeed, the diagonal mixed count vanishes. Summing the off-diagonal mixed counts over $v$ gives $\sum_{x\in N_R(u)}b_x$ by first choosing the red neighbor $x$. This proves the identity for each individual vertex.

For an integer threshold $0\le t\le\beta$, put $H_t=\{x:\beta-b_x>t\}$. The identity gives
\[
Q_u+d_u\beta\le mD+d_ut+(\beta-t)|N_R(u)\cap H_t|.
\]
The right side counts a budget of $t$ at each red neighbor and up to $\beta-t$ extra at each neighbor in $H_t$.

When $m>8D$ and $m\ge300$, orient the majority color red. Every blue degree belongs to the low branch of $b(m-b)\le mD$. Choose $\beta$ as the largest integer on that branch. Then $mD<(\beta+1)(m-\beta-1)\le(m-\beta)\beta+m\le d_u\beta+m$, and hence
\[
Q_u < m+d_ut+(\beta-t)|N_R(u)\cap H_t|.
\]
Thus a large deficit forces many red neighbors that themselves lie below the blue-degree threshold. It also yields a global bias improvement. If $0<\eta<1+4\log_2(17/20)$, the localized shortfall estimate at an unbounded sequence of actual eightfold jumps gives $Q_u>N^{1+\eta}-D$ on all but $o(N)$ rows in the red-majority orientation. Taking $t=\lfloor N^\eta/4\rfloor$ shows that all but $o(N)$ red neighborhoods contain $\Omega(N^\eta)$ vertices whose blue degree is at least $t+1$ below $\beta$. Summing the exact transfer and using $\sum_{u}\sum_{x\in N_R(u)}(\beta-b_x)=\sum_x d_x(\beta-b_x)$ gives
\[
\frac1N\sum_x(\beta-b_x)\ge \frac{\sum_u Q_u-Nm}{Nm}.
\]
The ordered-statistics version of the shortfall bound therefore forces average excess red degree of order at least $N^{1+4\log_2(17/20)}/(\log N)^2$ above the integer baseline $m-\beta$ on those scales.

The finite Lean source states the exact balance, the threshold bound and the strict integer-rounding transfer. The asymptotic consequences above use the separately documented shortfall quantile argument. The census checks the identities and inequalities directly on every labelled graph of orders two through six and 256 reproducible complements of sparse circular graphs up to order 257. It evaluated 232,860 individual rows, 2,542,006 threshold inequalities and 408,692 instances satisfying the strict integer ceiling. Neither the census nor these conditional consequences establish the existence of the diagonal Ramsey root limit.
