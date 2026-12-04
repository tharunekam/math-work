# A zero-free half-plane for a saturated rectangle

Let $1\le k<m$, and consider a matching on $m$ rows and exactly $k$ columns. Its cost $C$ has a nonvanishing MGF throughout $\Re z<m$ whenever
$$
 \left(\frac m{m-k}\right)^{k-1}\le 2 .
$$
This strengthens the [quadratic disk estimate](saturated-quadratic.md) on the same saturated side. The result also applies after transposing the matrix. The case $k=m=n=1$ has the exponential law. The all-dimensions conjecture is open here.

In column $j$, subtract its minimum $U_j$ from every entry. Exponential order statistics give $U_j\sim\operatorname{Exp}(m)$, independent of the minimizing row and of the residual column. Indeed the minimum's density is $m e^{-m s}$, the minimizing row is uniform, and, conditionally on that row, the other $m-1$ excesses are independent unit exponentials by memorylessness. All columns are independent. Each size-$k$ matching uses every column, hence
$$
 C=S+D,\qquad S=\sum_{j=1}^k U_j,\qquad S\perp D,
$$
where $D$ is the minimum matching cost in the residual matrix. In particular $D\ge0$ and
$$
 p=\Pr(D=0)=\frac{(m)_{\underline{k}}}{m^k}.
$$
In fact each residual column has one zero almost surely, and the zero edges implement a matching exactly when their minimizing row labels are distinct.

The positive-real boundary value of the residual transform follows from the [normalized queue recurrence](queue-cayley.md). Write $w=(1-u)^{-1}$, take $u\uparrow1$ real, and write $L_{i,d}=\lim_{w\to\infty}Q_{i,d}(w)$. These limits exist by triangular induction because $m>k$. For $d\ge1$, the coefficient of $w$ in $x_{i,d}$ is $d(1/i-1/m)>0$. The preceding-row term divided by $x_{i,d}$ tends to zero; the same-row term yields
$$
 L_{i,0}=1,\qquad
 L_{i,d}=\frac{i(i-d+1)}{d(m-i)}L_{i,d-1}
 =\binom id\left(\frac{i}{m-i}\right)^d.
$$
This is another way to evaluate a boundary coefficient; the predecessor recorded an [earlier endpoint numerator evaluation](https://github.com/tharunekam/math-work/blob/c553f8934821ffbee3e332ab45d1e6b2c5a12ac5/research/math-fleet/workers/w08/STATE.json). With $P_0=(m-1)_{\underline{k}}/m^k$ the queue identity gives $F(mu)=P_0w^k\sum_dQ_{k,d}$. On the other hand $E e^{muS}=w^k$ by the exponential law. Monotone convergence for the nonnegative residual now shows
$$
 E e^{mD}=P_0\left(\frac m{m-k}\right)^k
 =p\left(\frac m{m-k}\right)^{k-1}.
$$
This calculation also proves finiteness of that boundary exponential moment.

For $k\ge2$ two columns can have the same minimizing row with positive probability, so $\Pr(D>0)>0$. For every complex $z$ with $\Re z<m$,
$$
 \left|E e^{zD}-p\right|
 \le E[e^{(\Re z)D};\,D>0]
 < E[e^{mD};\,D>0]\le p .
$$
Thus the residual transform has positive real part, and multiplication by $(1-z/m)^{-k}$ gives the claimed zero-free half-plane. This last finite transform follows directly from independence and integrability. The case $k=1$ has $D=0$ and gives the conclusion directly. The inequality in the dimension condition may be non-strict because the middle comparison is strict for every $\Re z<m$.
