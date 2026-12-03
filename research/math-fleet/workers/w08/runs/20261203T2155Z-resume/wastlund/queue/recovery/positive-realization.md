# Positive walks for matching numerators

Normalize the numerator by $P(0)=1$ and write $F((mn/k)u)=P(u)/Q(u)$. In the positive holding-path model,
\[
P(u)=\sum_\pi w_\pi\prod_{v\notin\pi}(1-\alpha_v u).
\]
Every real $u<1$ gives $P(u)>0$. Also $P(1)>0$. Take a trajectory that makes all births before any death and then every remaining death before absorption. This path has strictly positive probability and visits every unit holding coefficient. Indeed the unnormalized denominator at $(i,j)$ at $u=1$ is
\[
(k-i)[m(n-k)+kj]+j(m-k)n.
\]
Here $j$ is the number of deaths, so its vanishing set is on the no-death boundary or on the final-stage boundary. Both are visited by the chosen trajectory.

If $P(u)=\det(I-uD)$ with $D$ entrywise nonnegative, then every $\operatorname{tr}(D^r)$ is nonnegative, equivalently the coefficients of $-\log P$ are nonnegative. Perron–Frobenius gives the zero-free disk directly. If the spectral radius $\rho(D)\ge1$, the real number $1/\rho(D)\in(0,1]$ would satisfy $P(1/\rho(D))=0$.

**Three-edge realization.** With $\beta_1=2/3,\ \beta_2=m/[3(m-1)],\ \beta_3=n/[3(n-1)]$ and $\gamma=1/[9(m-1)(n-1)]$, Wästlund's equations (37)–(38) give $P=\prod_j(1-\beta_j u)-\gamma u^2$. A nonnegative matrix for all $m,n\ge3$ is
\[
D=\begin{pmatrix}\beta_1&\gamma&0\\1&\beta_2&\beta_3\\1&0&\beta_3\end{pmatrix}.
\]
The two-cycle contributes $-\gamma u^2(1-\beta_3u)$ to its determinant, and the three-cycle contributes $-\gamma\beta_3u^3$. This is a walk realization of a known matching-size result.

**A univariate finite sufficient condition.** Write $P(u)=\sum_{r=0}^d p_r u^r$. For any $N\ge d$ form $A_N(s)=\sum_{r=0}^d p_r s^r/(N)_r$, using the falling factorial, and $x_j=-[s^j]s A_N'(s)/A_N(s)$. In Laffey's Newton-matrix construction, put $x_1$ on the diagonal, $x_{j+1}$ on the $j$th subdiagonal, and $1,2,\ldots,N-1$ on the first superdiagonal, with all remaining entries zero. If $f_r$ is the characteristic polynomial of the leading principal $r$-block, expansion of the determinant yields
\[
f_{r+1}(t)=t f_r(t)-\sum_{j=0}^r(r)_j x_{j+1} f_{r-j}(t),\quad f_0=1.
\]
Differentiation gives the same recursion for $r![s^r]\exp(ts)A_N(s)$ through $r=N$. Consequently $f_N(t)=t^NP(1/t)$, and nonnegative $x_1,\ldots,x_N$ give a positive walk realization. This is a sufficient condition in one variable, with no independent perturbations of the holding marks. Its proof for arbitrary parameters requires a dimension and positivity certificate.

Exact rational computation supplies such realizations for the square sizes $3,4,5$, with dimensions $3,68,282$ respectively. It also checks the characteristic polynomial. The dimension 68 construction at $(k,m,n)=(4,4,11)$ has a negative $x_{20}$, so this dimension does not give a uniform size-four matrix by these formulas. Run the adjacent positive_realization.py script. The fixed-size Hurwitz certificates prove disk stability for all rectangles at sizes four through six without this realization.

**A Cayley obstruction.** In the compression $P(u)=\det(I-uB)$, let $C=(I+B)(I-B)^{-1}$, which exists by $P(1)>0$. A finite zero $u$ of $P$ gives an eigenvalue $c=(u+1)/(u-1)$, with $\operatorname{Re}(c-1)=2(\operatorname{Re}u-1)/|u-1|^2$. At $k=m=n=9$ two nonreal zeros have $\operatorname{Re}u<1$, as certified by trace_routh.py. All real zeros have $u>1$, hence all corresponding real $c>1$. Zero eigenvalues of $B$ supply $c=1$. Therefore the real-part minimum among the spectrum of $C$ is strictly below every real eigenvalue. This rules out similarity of $C$ to a real M-matrix, even if extra zero modes are added to $B$. A real M-matrix $aI-M$ with $M\ge0$ always has the real eigenvalue $a-\rho(M)$ attaining the minimum real part. Accretivity in a positive inner product does not have this obstruction.

**Obstructions to independent holding marks.** For $k=m=n=6$, the skip indicators of the no-death vertices $(2,0)$ and $(3,0)$ have marginal probabilities $1/6,4/9$ and joint probability $1/6$. The $xy$ coefficient of the reciprocal complement polynomial after marking only these vertices is $2(1/6)(4/9)-1/6=-1/54$. More strongly, at $k=m=n=12$, give all no-death vertices the same mark $u$ and all other vertices mark zero. The first death occurs after $i$ births with probability $(i/k)\prod_{a<i}(1-a/k)$. There are then $k-i$ skipped marked vertices. The resulting polynomial is $\sum_i(i/k)\prod_{a<i}(1-a/k)(1-u)^{k-i}$. Its exact Cayley Routh test has two sign changes, hence two zeros in the open unit disk. See boundary_marks.py. These examples leave the linked univariate matching specialization untouched.

Primary sources. [Wästlund, arXiv:2602.07563](https://arxiv.org/abs/2602.07563) and [Laffey, arXiv:1005.0929](https://arxiv.org/abs/1005.0929).
