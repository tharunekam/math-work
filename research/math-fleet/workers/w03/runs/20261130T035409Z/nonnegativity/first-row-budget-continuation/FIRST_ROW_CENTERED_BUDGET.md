# A positive variance reservoir and a degree-nine mean-log obstruction

## Result and boundary

This note continues the exact first-row prime recurrence. It proves an
orthogonal expansion for the logarithm which retains the correlations
of every selected prime and mixed divisor. In particular, both its
mean and its variance series have nonnegative coefficients. These give
an explicit positive part of the first-row coefficient, leaving only
centered moments of order at least three in the remaining budget.

The tempting coefficientwise mean-log comparison is false at the
actual degree-complete cutoff:
\[
\boxed{[x^9]\left\{
\mathbb E\!\left[2\sinh(L_D/2)\right]
-2\sinh(\mathbb E L_D/2)\right\}=-1/1024.}
\tag{1}
\]
The actual first-row coefficient at this degree is nevertheless
\[
\boxed{A_{1,9}=a_9=4753/98304>0.}
\tag{2}
\]
Thus (1) is an obstruction to a proposed lower bound, not a negative
first-row coefficient. No general first-row or full-coefficient sign
claim follows from this work.

The positive variance formula is universal. The negative comparison
is proved symbolically and checked with the eight actual odd-prime
states through degree nine. A separate four-state scalar check at
the logarithmic index 15 verifies that the mixed-prime term really
is retained. There is no coefficient-range search, large engine,
native Lean check, or novelty claim.

## 1. Exact finite-cutoff setting

Fix a degree bound \(N\). Independently select each odd prime
\(p\le N\) with probability \(1/(p+1)\), let \(I_p\) be its indicator,
and put \(D=\prod_{I_p=1}p\). All series identities can be read in
\(\mathbb Q[x]/(x^{N+1})\); no infinite random integer or analytic
limit is used.

The frozen first-row report defines
\[
R_D(x)=\prod_{e\mid D}(1-x^e)^{\mu(e)},\qquad
L_D(x)=-\log R_D(x),\qquad
\mathcal A_D(x)=R_D^{-1/2}-R_D^{1/2}=2\sinh(L_D/2).
\tag{3}
\]
Let \(a(x)=\mathbb E\mathcal A_D(x)\), so that \(a_n=[x^n]a=A_{1,n}\)
for \(n\le N\). The prescribed probability of a particular \(d\) is
\[
\Pr(D=d)=\frac{1}{d\prod_{p\le N,\ p\ {\rm odd}}(1+1/p)}.
\]
All expectations below use this same probability law.

For \(k\ge1\), expanding the formal logarithm in (3) gives
\[
L_D(x)=\sum_{k=1}^{N}Y_k(D)\frac{x^k}{k},\qquad
Y_k(D)=\sum_{e\mid \gcd(D,k)}\mu(e)e
      =\prod_{\substack{p\mid k\\p\le N,\ p\ {\rm odd}}}(1-pI_p).
\tag{4}
\]
In particular all multiples \(k\), including powers of a selected
prime, remain in the logarithm. For \(k\le N\) every prime that can
affect \(Y_k\) is present in the cutoff.

In the completed kernel the first index is one, so the only possible
odd dilation divides \(\gcd(1,n)=1\). There is no extra prime-power
dilation to omit. The already reviewed prime-two identity is
\[
\Gamma_{1,n}=\frac{2+(-1)^{n+1}}3\,a_n.
\tag{5}
\]
Its multiplier is positive; no higher two-dilation is possible.
Consequently the first-row assertions here have their exact full
kernel meaning. They do not control other entries or the full
anti-diagonal sum for \(e_n\).

## 2. Orthogonal expansion with positive deterministic coefficients

For \(k\le N\), write
\[
\rho(k)=\prod_{\substack{p\mid k\\p\ {\rm odd}}}\frac1{p+1},
\qquad
W_p=p-p(p+1)I_p.
\tag{6}
\]
The two values of \(W_p\) are \(p\), with probability \(p/(p+1)\),
and \(-p^2\), with probability \(1/(p+1)\). Direct calculation gives
\[
\mathbb E W_p=0,\qquad
\mathbb E W_p^2=p^3,\qquad
\mathbb E W_p^3=-p^4(p-1).
\tag{7}
\]
For each squarefree odd \(e\) formed from the cutoff primes, define
\[
W_e=\prod_{p\mid e}W_p,\quad W_1=1,\qquad
F_e(x)=\sum_{\substack{1\le k\le N\\e\mid k}}
          \frac{\rho(k)}{k}x^k.
\tag{8}
\]
The coefficients of every \(F_e\) are nonnegative, and \(F_e\) starts
in degree \(e\) when \(e\le N\). For \(e>N\) it is zero in the
truncated ring.

The identity
\[
1-pI_p=\frac{1+W_p}{p+1}
\]
and a finite product expansion in (4) prove
\[
\boxed{L_D(x)=\sum_e W_e F_e(x).}
\tag{9}
\]
This includes \(e\) with two, three, or more distinct primes. It is
not a sum of single-prime approximations to \(L_D\).

Independence and (7) imply
\[
\mathbb E(W_eW_f)=
\begin{cases}
e^3,&e=f,\\
0,&e\ne f.
\end{cases}
\tag{10}
\]
Indeed, if \(e\ne f\), a prime in their symmetric difference appears
exactly once, and its expectation is zero. If \(e=f\), each prime
appears twice.

Therefore, with
\[
\ell=\mathbb E L_D,\qquad Z_D=L_D-\ell,\qquad
V=\mathbb E Z_D^2,
\]
we obtain the two universal identities
\[
\boxed{\ell(x)=F_1(x)=\sum_{k=1}^{N}\frac{\rho(k)}k x^k,}
\qquad
\boxed{V(x)=\sum_{e>1}e^3F_e(x)^2.}
\tag{11}
\]
The coefficient of \(\ell\) at every positive degree is strictly
positive, and every coefficient of \(V\) is nonnegative.

Equivalently, the logarithmic coefficient covariance is
\[
\boxed{
\operatorname{Cov}(Y_i,Y_j)
=\rho(i)\rho(j)
\left(\prod_{\substack{p\mid\gcd(i,j)\\p\ {\rm odd}}}(1+p^3)-1\right)
\ge0.}
\tag{12}
\]
This follows either from (10), or by expanding the product over shared
primes. It concerns \(Y_i\), the logarithmic coefficients. It does not
assert positive association of all their nonlinear functions, or a
nonnegative covariance for the half-power coefficients \(g_i\).
The frozen degree-seven negative covariance for those \(g_i\) is
fully consistent with (12).

### Mixed-prime contribution cannot be dropped

For the logarithmic index 15, the four choices of primes 3 and 5 give
\[
\mathbb E Y_{15}=1/24,\qquad
\mathbb E Y_{15}^2=(7/4)(7/2)=49/8.
\]
Thus
\[
\operatorname{Var}(Y_{15})
=\frac{3527}{576}
=\frac{3^3+5^3+15^3}{24^2}.
\tag{13}
\]
The term \(15^3/24^2=375/64\) is the mixed term \(e=15\) in
(10)--(11). Keeping only \(e=3,5\) would miss it. Other actual primes
through 15 do not divide 15, so averaging them multiplies these scalar
expectations by one; no changed cutoff is being substituted.

## 3. A positive reservoir and the exact remaining inequality

Let \(M_r(x)=\mathbb E Z_D(x)^r\). Since \(M_1=0\), the formal
addition formula for the hyperbolic sine gives
\[
a(x)=P(x)+T(x),
\tag{14}
\]
where the explicitly nonnegative part is
\[
\boxed{
P(x)=2\sinh(\ell(x)/2)+\frac14\sinh(\ell(x)/2)V(x),}
\tag{15}
\]
and the remaining series is exactly
\[
\begin{aligned}
T(x)={}&
2\sinh(\ell/2)
 \sum_{j\ge2}\frac{M_{2j}(x)}{2^{2j}(2j)!}\\
&+2\cosh(\ell/2)
 \sum_{j\ge1}\frac{M_{2j+1}(x)}{2^{2j+1}(2j+1)!}.
\end{aligned}
\tag{16}
\]
Every product in the definitions of \(M_r\) is formed from the same
random \(D\). No product of means is inserted.

Formula (15) has nonnegative coefficients because \(\ell,V\) do.
In particular \(P_n\ge\rho(n)/n>0\). Also \(V_6=3/16\), so for
\(7\le n\le N\),
\[
P_n\ge \frac{\rho(n)}n+
       \frac{3}{128}\frac{\rho(n-6)}{n-6}.
\tag{17}
\]
These are bounds for \(P_n\), not unconditional lower bounds for
\(a_n=P_n+T_n\).

All nonconstant \(F_e\) with \(e>1\) start in degree at least three.
Hence \(Z_D\) starts in degree three and \(M_r\) starts in degree at
least \(3r\). The sums in (16) are finite at each coefficient. The
series \(T\) starts in degree nine. Thus, structurally,
\[
a_n=P_n>0\quad(1\le n\le8).
\tag{18}
\]
This small statement follows from the degree bounds, not a scan.
At higher degrees neither the odd nor the even centered moments in
(16) have been assigned a coefficient sign.

The precise unproved condition left by this route is
\[
\boxed{T_n\ge-P_n\quad\hbox{for every }n\ge9.}
\tag{19}
\]
It is necessary and sufficient for the remaining first-row signs in
this decomposition. A stronger usable bound,
\[
T_n\ge-\{P_n-\rho(n)/n\},
\tag{20}
\]
would give \(a_n\ge\rho(n)/n>0\), but (20) is not established either.
The purpose of (14)--(19) is to isolate the unbounded obligation in
centered moments of order at least three, after evaluating and
signing the entire variance contribution exactly. It is not a claim
that this reformulation alone solves, or is demonstrably easier than,
the earlier antisymmetric prime-extension budget.

The next tempting simplifications, \(T_n\ge0\) or
\(a_n\ge[x^n]\,2\sinh(\ell/2)\), both fail in the bounded test below.
Thus (19) cannot be replaced by either nonnegative-remainder claim.

## 4. Exact degree-nine falsification of mean-log majorization

At degree nine the actual odd primes are exactly 3, 5, and 7.
Every product of two distinct such primes exceeds nine. Consequently
\[
R_D(x)\equiv
\frac{1-x}{(1-x^3)^{I_3}(1-x^5)^{I_5}(1-x^7)^{I_7}}
\pmod{x^{10}}.
\tag{21}
\]
This deletion of higher-degree factors is exact at this degree.
It is not an unrestricted single-prime model. For example, the factor
at \(3\cdot5=15\) must return when the degree reaches 15.

The mean logarithm through degree nine is
\[
\ell=x+\frac{x^2}{2}+\frac{x^3}{12}
+\frac{x^4}{4}+\frac{x^5}{30}
+\frac{x^6}{24}+\frac{x^7}{56}
+\frac{x^8}{8}+\frac{x^9}{36}.
\tag{22}
\]
For the centered logarithm,
\[
Z_D=\sum_{p=3,5,7}
\left(I_p-\frac1{p+1}\right)\log(1-x^p)
\pmod{x^{10}}.
\]
The variance from primes at least five starts in degree at least ten.
The only nonzero variance coefficients through nine are
\[
V_6=3/16,\qquad V_9=3/16.
\tag{23}
\]
The only cubic centered coefficient through nine is
\[
(M_3)_9=
-\mathbb E(I_3-1/4)^3=-3/32.
\tag{24}
\]
Moments \(M_r\) with \(r\ge4\) start after degree nine.
Since \([x^3]\sinh(\ell/2)=1/16\), formulas (15)--(16) give
\[
\left[x^9\right]\frac14\sinh(\ell/2)V=3/1024,\qquad
T_9=(M_3)_9/24=-1/256.
\tag{25}
\]
Their sum is \(-1/1024\), proving (1).

There is an equivalent direct odd-order accounting:
\[
[x^9]\{\mathbb E L_D^3-\ell^3\}
=[x^9]\{3\ell V+M_3\}
=3/64-3/32=-3/64,
\]
\[
[x^9]\{\mathbb E L_D^5-\ell^5\}
=[x^9](10\ell^3V)=15/8.
\tag{26}
\]
For odd orders at least seven the differences start after degree
nine. The weights of the cubic and fifth terms in \(2\sinh(L/2)\)
are \(1/24\) and \(1/1920\). Hence their combined difference is
\[
\frac{-3/64}{24}+\frac{15/8}{1920}=-1/1024.
\]
In particular, even the coefficientwise cubic comparison
\(\mathbb E L_D^3\ge\ell^3\) is false. The cubic coefficient itself is
positive: \([x^9]\mathbb E L_D^3=641/1512\).

Expanding the explicit deterministic series (22) gives
\[
[x^9]\,2\sinh(\ell/2)=4849/98304,\quad
P_9=5137/98304,\quad
T_9=-384/98304.
\tag{27}
\]
The actual coefficient is their sum \(4753/98304\), as claimed.
Both the odd first row and the full first row are positive here:
the prime-two multiplier in (5) is one for \(n=9\).

Positive coefficients of the mean logarithm, positive logarithmic
covariances, and convexity at real arguments therefore do not justify
the failed coefficientwise lower bound. The computation makes no
statement against real-variable Jensen inequalities.

## 5. Reproduction, input scope, and attribution

Run the local standard-library checker:

~~~sh
python3 -B verify_centered_first_row.py
~~~

It reads and verifies the frozen same-repository input reports by
SHA256, uses exact rational logarithmic coefficients and formal
exponential recurrences for the eight states at degree nine, and
checks the independent four-state scalar identity (13). It checks
the statewise expansion (9), the variance identity, the centered
reconstruction, every rational in (23)--(27), and the positive
actual value. It does not run the earlier large coefficient engine
or infer a general sign from these finite values.

The first-row normalization and coupled prime recurrence come from
the frozen first-row-prime-recurrence packet. The complete kernel and
the restriction to first-row dilations come from the frozen
complete-mean-operator packet. The entrywise-quarter packet supplies
the already established boundary against an unrestricted quarter
condition. Exact input hashes are recorded in the manifest.

The root coordinator suggested testing the positive mean logarithm
and a possible mean-log comparison; it independently checked the
degree-nine scalar derivation before freezing. The earlier
first-row author noted an unused positive-denominator representation.
Those contributions are not independent approval of this packet.
The orthogonal centered expansion, complete variance accounting, and
the report/checker here were prepared by coordinator_adapter.
Independent review is a separate gate.

All claims here are ordinary formal-series mathematics and bounded
exact arithmetic. The remaining conditions (19)--(20) are not proved.
Neither full first-row nonnegativity nor the full catalogue sign is
proved or refuted.
