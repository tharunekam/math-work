# A conditional growth profile for diagonal Ramsey numbers

For the actual $R_k=R(k,k)$, every row has the same implication. If $k$ is at least the given cutoff and $(R_k-1)^{1/k}$ is at least $u/v$, then $R_{k+1}/R_k$ is at most $s^2/(s-1)$. A jump above that ratio therefore certifies that the preceding normalized value was below the row's threshold.

| $s$ | $u/v$ | First admissible $k$ | $R_{k+1}/R_k$ ceiling |
|---:|---:|---:|---:|
| 3 | 18/5 | 795 | 9/2 |
| 4 | 25/8 | 352 | 16/3 |
| 5 | 11/4 | 490 | 25/4 |
| 6 | 5/2 | 312 | 36/5 |
| 7 | 7/3 | 140 | 49/6 |
| 8 | 13/6 | 208 | 64/7 |
| 9 | 41/20 | 189 | 81/8 |
| 10 | 2/1 | 70 | 100/9 |
| 12 | 9/5 | 276 | 144/11 |
| 16 | 13/8 | 192 | 256/15 |
| 20 | 3/2 | 460 | 400/19 |
| 24 | 10/7 | 336 | 576/23 |

## Integer certificate

For $t=\lfloor k/s\rfloor$, put $Q=(v s^2)^s$ and $P=u^s(s-1)^{2(s-1)}$. The table certifies $2(t_0+1)Q^{t_0}\le P^{t_0}$, $Q(t_0+2)\le P(t_0+1)$, $Q\le P$, and $vs^2\le u(s-1)^2$. The first inequality fails at $t_0-1$ for every row. This establishes minimality of the listed initial block for the particular polynomial reserve, without asserting optimal graph cutoffs.

Induction and interpolation through $r=k-st$ give
\[
 2(t+1)(vs^2)^k\le u^k(s-1)^{2(k-t)}.
\]
The weighted maximum-clique trace estimate yields $L(s-1)^{2(k-t)}\le s^{2k}$ for the number $L$ of traces of size at most $t$. Let $D=R_k-1$. The row hypothesis and the first-moment lower bound absorb both the low traces and the clique itself, giving $(t+1)(L+k)\le D$. The larger traces $H$ obey $(t+1)H\le |I|D$, therefore all degrees are at most $sD$. The mixed-neighborhood product argument gives the displayed consecutive bound.

The mathematical inputs are the classical Erdős first-moment lower bound, the Erdős–Szemerédi maximum-clique trace argument, and the bounded vertex-deletion ratio for dense graphs developed by Conlon–Fox–Sudakov and Wigderson. These finite certificates use the actual preceding Ramsey value as an input. They establish neither the occurrence of a specified normalized value nor convergence. The integer table and native Lean verification statuses are recorded independently.