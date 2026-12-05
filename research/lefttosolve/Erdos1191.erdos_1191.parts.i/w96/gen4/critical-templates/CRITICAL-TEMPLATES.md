# Integer Sidon sets near critical quadratic models

Write $X_A(x)=|A\cap[1,x]|$. A sequence of size $a_n\asymp n^2\log n$ would have positive critical lower limit if every prescribed mark could be retained with a bounded relative displacement. Two plausible choices of these marks impose stronger restrictions than their growth rates suggest. All logarithms below are natural.

## Piecewise quadratic marks

Let $N\ge3$, let $\lambda,\mu$ be real, and let $I$ be any half-open interval of length at most $1/2$. A Sidon set of integers contains at most

$$
 C N\exp\!\left(-c\frac{\log N}{\log\log N}\right)
$$

marks of the form $\lambda n^2+\mu+e$, with $N\le n<2N$ and $e\in I$. The constants are absolute.

Choose one representing index for each such mark. At a fixed index, the permitted interval contains at most one integer, so different marks receive different indices. If $i^2+j^2=k^2+l^2$, the two corresponding integer pair sums differ by $e_i+e_j-e_k-e_l$. Its absolute value is strictly less than one. The sums agree, and Sidon uniqueness recovers the same unordered indices, including doubles. The chosen squares therefore form a Sidon subset of the squares through $(2N)^2$. The estimate is Corollary 1.2 of Croot, Mao, Pohoata, Sheffer and Yip. The older Landau–Ramanujan count of sums of two squares gives the weaker factor $(\log N)^{-1/4}$ directly. [2026 preprint](https://arxiv.org/abs/2606.17487) · [Alon–Erdős background](https://www.erdosproblems.com/773)

Residuals $|e|\le E$ need at most $\lceil4E\rceil+1$ such bins. The estimate adds over any family of templates, even if their permitted marks overlap. For example, suppose that on each dyadic rank shell $N=2^j$ there are at most $(\log N)^B$ templates, each with $\lambda\asymp\log N$, $|\mu|\le(\lambda/2)N^2$, and $E\le(\log N)^B$, with uniform implied constants. Every infinite integer Sidon subset of their union satisfies

$$
 X_A(x)\frac{(\log x)^b}{\sqrt{x}}\longrightarrow0
 \qquad\text{for every fixed real }b.
$$

Indeed every mark on shell $N$ has size $\asymp N^2\log N$ for large $N$. Put $Y=\sqrt{x/\log x}$. Only shells $N\ll Y$ contribute. For $N\le\sqrt Y$ the number of admitted marks is $O(\sqrt Y(\log Y)^{2B})$ by the bin bound and a geometric sum. Above $\sqrt Y$ the exponential saving is uniformly at most $\exp(-c'\log Y/\log\log Y)$, and $\sum_{N\ll Y}N\ll Y$. These bounds imply the displayed limit. This applies to the earlier integer cores $K n^2(1+\lfloor\log_2 n\rfloor)$ with arbitrary polylogarithmic perturbations, deletions and multiple choices at each rank. The previous example exhibits two nearly equal real differences. [Earlier construction](../real-obstruction/REAL-SHELL-OBSTRUCTION.md)

There is an independent explicit obstruction for a full shell with one mark per index. Let $P$ be the product of the first $k$ odd primes, with $16P\le N$. Partition the divisors $d$ of $P$ into intervals $[b,9b/8)$ with successive endpoints $b=(9/8)^j$. One interval contains at least $2^k/(1+\log P/\log(9/8))$ divisors. Choose an odd positive integer $v$ within one of $3Nb/P$. For each divisor $d$ in the interval put

$$
 i_d=(vP/d-d)/2,\qquad j_d=(vP/d+d)/2.
$$

These are integer indices in $[N,2N)$. In fact $d\le P\le N/16$ and $(3N-N/16)8/9<vP/d\le3N+N/16$. Their differences $j_d-i_d=d$ distinguish the index pairs, while $j_d^2-i_d^2=vP$ is constant. If all indices are used by distinct increasing integer marks with $|a_i-\lambda i^2-\mu|\le E$, their positive gaps lie in a common interval of length $4E$. Hence

$$
 4E+1\ \ge\ \frac{2^k}{1+\log P/\log(9/8)}.
$$

The prime number theorem gives $k=(1+o(1))\log N/\log\log N$ for the largest permissible primorial. This full-shell lower bound therefore forces $E\ge\exp((\log 2-o(1))\log N/\log\log N)$. It makes no density assumption on the allowable gap spectrum.

## Smooth critical marks

Fix $c>0$, $E\ge0$, and $f(x)=c x^2\log x$. Suppose $J\subseteq\mathbb N$ and $a_n$ for $n\in J$ are integer elements of a Sidon set with $|a_n-f(n)|\le E$. For every integer $m>4E+2$ there are positive constants $c_1,c_2,c_3$, depending only on the fixed parameters, such that for all sufficiently large $X$,

$$
 \#\big([c_1X,c_2X]\cap\mathbb N\setminus J\big)
 \ \ge\ c_3\,X/(\log X)^{m-1}.\tag{1}
$$

Thus bounded integer perturbations of the full smooth sequence, even at all sufficiently large indices, cannot be Sidon. The estimate still permits a deletion set of density zero. Establishing or excluding a dense Sidon subsequence of the smooth model requires additional information.

### Simultaneous short differences

Write $T>1$, $U=\log T$, and take a candidate common gap $y=e^v$ with $U\le v\le U+\log2$. For each $h=1,\dots,m$, let $z_h$ be the large real solution of $h f'(z_h)=y$. Let $W(s)$ be the positive solution of $W e^W=s$, and put $F(u)=1/W(e^u)$. Direct substitution in $f'(z)=2cz(\log z+1/2)$ gives

$$
 z_h(e^v)=e^v b_h F(v+d_h),\qquad b_h=(2ch)^{-1},\quad d_h=1/2+\log b_h.
$$

All $d_h$ are distinct. Fix a sufficiently small constant $\eta>0$ depending only on $c,m$. For a subset of $v$ of measure $\gg_{c,m,\eta} U^{-m}$, simultaneously

$$
 \operatorname{dist}(z_h(e^v)-h/2,\mathbb Z)<\eta/U
 \qquad (1\le h\le m).\tag{2}
$$

Here is a proof with the frequency uniformity required for the shrinking intervals. Set $D=d/du$ and $G=(D+1)F$. The inverse relation gives $F'=-F^2/(1+F)$ and $F(u)=u^{-1}(1+O(\log u/u))$. For each fixed $k$,

$$
 G^{(k)}(u)=(-1)^k k!u^{-k-1}(1+O_k(\log u/u)).
$$

Indeed $F$ and all its derivatives are analytic functions of the small variable $F(u)$, obtained by repeated application of $-F^2(1+F)^{-1}d/dF$. The leading coefficient of the $k$th derivative is $(-1)^k k!F^{k+1}$. Adding $F^{(k+1)}$ preserves this leading term.

For the $m$ derivative orders $j=1,\ldots,m$, the matrix with entries $e^{-v}(d/dv)^j z_h(e^v)$ has determinant asymptotic to $C_{c,m}v^{-m^2}$ with $C_{c,m}\ne0$. First remove the $b_h$ factors. Triangular row operations reduce $(D+1)^jF$ to $D^rG$ for $0\le r<m$. On the first $k+1$ columns, take the divided difference at the distinct translations $d_1,\ldots,d_{k+1}$, for $0\le k<m$. This is an invertible constant triangular change of columns. Taylor expansion with the displayed derivative estimates gives the transformed entry

$$
 \frac{(-1)^{r+k}(r+k)!}{k!}\,v^{-r-k-1}(1+O_{c,m}(\log v/v)).
$$

After factoring the row and column powers of $v$, the limiting matrix has nonzero determinant: removing signs and $k!$ gives the positive definite matrix $(\int_0^\infty t^{r+k}e^{-t}\,dt)_{r,k}$. The row and column powers together sum to $m^2$.

For any nonzero integer vector $\ell$ with $\|\ell\|_\infty\le H=\lceil U^{m+3}\rceil$, put $\Phi(v)=\sum_h\ell_h z_h(e^v)$. The inverse matrix bound now gives

$$
 \max_{1\le j\le m}|\Phi^{(j)}(v)|\gg_{c,m} T U^{-m^2}.
$$

The bound uses that each normalized matrix entry is bounded, so every cofactor is bounded. Through order $m+1$ all derivatives are $O_{c,m}(TH)$. Partition the $v$ interval into $O_{c,m}(H U^{m^2})$ intervals of length at most a sufficiently small constant times $(H U^{m^2})^{-1}$. On each, a derivative order attaining the lower bound at its left endpoint keeps at least half the bound throughout. For order $j\ge2$ the integral van der Corput test gives $O_{c,m}((TU^{-m^2})^{-1/j})$ on that interval. For $j=1$ integration by parts gives $O_{c,m}(U^{m^2}/T+HU^{2m^2}/T)$ sufficing for the same purpose. After summing the intervals,

$$
 \left|\int_U^{U+\log2} e^{2\pi i\Phi(v)}\,dv\right|
 \ll_{c,m} U^{C_m}T^{-1/m}
$$

for a finite exponent $C_m$, uniformly in the specified $\ell$. [Integral derivative test](https://warwick.ac.uk/fac/sci/maths/people/staff/acosta/topicsin_harmonicanalysis.pdf)

Take the periodic tent function equal to $\max(1-\|t\|/\delta,0)$, with $\delta=\eta/U$. Its integral is $\delta$, its Fourier coefficients are nonnegative with sum one, and their sum beyond frequencies $|k|>H$ is $O(1/(\delta H))$, by the squared-sinc coefficient formula. Apply this product of tents to $z_h-h/2$. The zero coefficient has contribution $(\log2)\delta^m$. The sum of the discarded coefficients is $O_m(1/(\delta H))=o(U^{-m})$, and the nonzero retained frequencies cost $O_{c,m}(U^{C_m}T^{-1/m})$ since the coefficient absolute sum is one. The product is at most one on its support. Its integral proves (2).

### Integer collisions and missing labels

When (2) holds choose the nearest integer $n_h$ to $z_h-h/2$. Uniformly for these fixed $h$, both $n_h$ and $n_h+h$ are $\asymp_{c,m}T/U$. The midpoint estimate, using $f'''(x)=2c/x$, gives

$$
 f(n_h+h)-f(n_h)=h f'(n_h+h/2)+O_{c,m}(U/T)=y+O_{c,m}(\eta+U/T).
$$

Choose $\eta$ so that the final error is less than $1/4$ for large $T$. If all $2m$ endpoints belong to $J$, the $m$ integer differences $a_{n_h+h}-a_{n_h}$ are positive and lie in an interval of length $4E+1/2$. The marks increase strictly for large indices because $f(n+1)-f(n)\to\infty$. The distinct spans $h$ give different ordered pairs of marks, hence their differences in a Sidon set must be distinct. An interval of that length contains at most $\lfloor4E+1/2\rfloor+1<m$ integers. At least one endpoint is missing.

Condition (2) holds on gap heights of Lebesgue measure $\gg T/U^m$ since $dy=e^v dv$. For a fixed missing index $n$ as lower endpoint with fixed span $h$, (2) forces $z_h$ into an interval of length $2\eta/U$ centered at $n+h/2$. The derivative $dy/dz_h=h f''(z_h)=O_{c,m}(U)$ bounds the corresponding interval of $y$ by $O_{c,m}(1)$. The upper endpoint case uses $n-h/2$ instead. Summing over the $2m$ roles shows there are $\gg T/U^m$ distinct missing indices in an interval $[c_1T/U,c_2T/U]$ with fixed positive endpoints $c_1<c_2$. Put $T=X\log X$ to obtain (1).

The classical Erdős bound concerns all infinite Sidon sets and controls their critical lower limit by an absolute constant. The smooth-model argument imposes an additive approximation condition on the actual integer marks. Hegyvári, Pach and Tang discuss related strictly convex quadratic generalized polynomials, bounded second differences and Ruzsa’s higher-degree Sidon construction. The second derivative of $cx^2\log x$ grows without bound. [Erdős 1191](https://www.erdosproblems.com/1191) · [Consecutive sums and reconstructing problems](https://arxiv.org/abs/2611.30462)

## Review and controls

A second reader checked the inverse formula, the determinant exponent, the frequency-uniform integral estimate, the shrinking-target volume and the conversion to missing indices. The results here have written mathematical proofs. No Lean certificate for the analytic argument accompanies this note. The inverse-phase proof applies with fixed $m,E,c$ throughout. It supplies no uniform estimate for $m$ increasing with $T$.

The determinant constant can also be calculated explicitly. With the columns in increasing order of $h$ it equals

$$
 C_{c,m}=\left(\prod_h b_h\right)\prod_{h<k}(d_k-d_h)\prod_{j=0}^{m-1}j!.
$$

Indeed the determinant of $((i+j)!)_{0\le i,j<m}$ is $\prod_{j=0}^{m-1}(j!)^2$. To see this, divide row $i$ and column $j$ by $i!$ and $j!$. The remaining entries $\binom{i+j}{i}$ are the Gram matrix of the unit lower triangular Pascal matrix, by Vandermonde’s convolution. The divided differences contribute the reciprocal of the translation Vandermonde. The retained tent weights have total absolute Fourier mass one for every smoothing width; allowing coefficients to grow with the number of grid points would invalidate the discrepancy estimate.

The [review script](review.py) checks the normalized determinant at dimensions 1 through 5 and $v=100,1000,10000$ with 160 decimal digits. It separately screens for simultaneous true gaps and verifies the resulting floor values using directed enclosures of the logarithms. For $c=1$, spans 1, 2 and 3 starting at 6302, 3378 and 2350 give the same integer gap 116580. A second triple gives 1884434. These are finite consistency checks. The proof gives witnesses arbitrarily far out. The script uses Python 3 and mpmath and reproduces [review.json](review.json).
