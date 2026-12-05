# The negative-real physical free energy at a saturated side and on the square

Let $C_{k,m,n}$ be the minimum cost of a size-$k$ matching on the independent unit exponential $m$-by-$n$ board. Write $F_{k,m,n}(z)=\mathbb E e^{zC_{k,m,n}}$ with the **unscaled** spectral variable $z$. For every finite pair $\alpha,\beta\ge1$ and every $a\ge0$ the real limit
\[
 L(\alpha,\beta,a)=\lim_{\substack{k\to\infty\\m/k\to\alpha,\ n/k\to\beta}}
             k^{-1}\log F_{k,m,n}(-ak)
\]
exists and is jointly continuous in these parameters. In particular this includes the square. When $\alpha>1,\ \beta=1$, the negative-mark free energy at $z=-mB$ has an explicit integral in the limiting stationary profile. For $0\le B\le1$ it extends holomorphically to disks of radius $(1-1/\alpha)^8/100000$ about each such real $B$. The same conclusions apply after transposition. This analyticity concerns the limiting free energy; finite-board complex zeros require separate control.

## A finite exact comparison

For $m'\le m,\ n'\le n$ all at least $k$, fix an $m'$-by-$n'$ subboard. At every realization its optimum is at least the full optimum, and they coincide when the full minimizing matching lies inside it. There is an almost surely unique full minimizer: the equality of any two distinct matching sums has probability zero. Row and column permutations preserve the law even after weighting by $e^{zC}$ for real $z\le0$, and act transitively on pairs of used vertex sets. The probability of containment under this tilted law is
\[
 p=\frac{\binom{m'}k\binom{n'}k}{\binom mk\binom nk}.
\]
The bound holds for every real $z\le0$:
\[
 p\,F_{k,m,n}(z)\le F_{k,m',n'}(z)\le F_{k,m,n}(z).
\]
The first inequality drops the strictly positive subboard contribution off the containment event. The second follows from the order of costs and the sign of $z$. No asymptotic independence is used.

Set $H(t)=t\log t-(t-1)\log(t-1)$ for $t\ge1$ with $H(1)=0$. Stirling's formula, or uniform entropy bounds on binomial coefficients, gives $k^{-1}\log \binom{m}{k}\to H(\alpha)$ including at $\alpha=1$. Normalized free-energy discrepancies are therefore bounded by differences of $H$ for each changed dimension. For finite positive surpluses, the [real variational proof](UNIFORMLY_NONSATURATED_FULL_DIAMETER_STRIP.md) gives the exponential rate at any negative real mark, by its real unique maximizer and the compact real Laplace principle. At zero the transform equals one. For a fixed interior pair one can first take dimensions equal to ceilings of the two ratios times $k$. Varying integer dimensions with the same limit changes the normalized logarithm by $o(1)$ by the comparison, applying it via componentwise minima for nonnested dimensions.

The estimates for two interior points at the same $a$ give
\[
 |L(\alpha',\beta',a)-L(\alpha,\beta,a)|
 \le |H(\alpha')-H(\alpha)|+|H(\beta')-H(\beta)|.
\]
They extend the interior limits continuously to one or both ratios equal to one; applying the same finite comparison to interior approximants gives the claimed boundary limits for all integer sequences. Uniformity in $a$ on bounded real intervals also follows directly. Indeed $|\partial_a[k^{-1}\log F(-ak)]|=\mathbb E_{-ak} C\le\mathbb E_0 C\le\sum_{j=1}^k j^{-2}<2$ by tilt monotonicity, subboard monotonicity, and the exponential square assignment expectation. This also permits replacing a tilt coefficient by any sequence tending to it. The interior rate used here can alternatively be obtained by the ordinary real compact-cutoff entropy maximization without the complex saddle analysis.

## Endpoint-free expression for the physical rate

Let $\tau=1/\alpha<1$, $c=1-\tau$, $h=1/(\beta-1)\ge1$. For $z=-mB$ the normalized parameters in the rectangular age integral satisfy $u=-B/\beta,\ v=-hB$. Set $\xi=\tau r,\ l=\tau-\xi,\ S=\tau/h+l$. Use $W=c+w$, $f=\int_\xi^\tau W(s)^{-1}ds$ from [the pressure construction](SINGLY_SATURATED_NEGATIVE_PRESSURE.md). At the real physical maximum write $Q=hq$ for the scaled quantile in the uniform label $0\le r\le1$. Its derivative is $Q'=\tau/[W(S+Bf)]$, and its normalized one-site factor is $K=W/c$, since $K(0)=1$ and $Y=hK/K(1)$ has initial value $hc$.

Up to constants independent of $B$, the real variational action per label is
\[
 \int_0^1\log Q'\,dr-Q(1)/h-(1+B)\int_0^1 Q\,dr
       +\int_0^1\log(W/c)\,dr .
\]
The term $-\log h$ from the original slope is independent of the mark. By Fubini $\int Q=\int(1-r)Q'$. Substitution and subtraction of the value at $B=0$, where $W_0=c+\tau r$ and $F(0)=1$, give the exact limiting real log transform at these interior ratios:
\[
 P_h(B)=-\int_0^1\left[
 \log(1+B f/S)+\frac{1+B l/S}{W(1+B f/S)}
                 -\frac{1}{c+\tau r}\right]dr .
\]
There is no terminal-cutoff logarithm in this expression. At $h=\infty$ use $S=l$, $f/S=F(w)$ with its continuous terminal extension, and $l/S=1$ almost everywhere. The finite-$h$ profiles converge uniformly at fixed real $B$, and hence $f/S$ converges at each $r<1$. All real integrands are uniformly bounded because $c\le W\le1$ and $0\le f/S\le1/c$. Dominated convergence gives $P_\infty(B)=\lim_{h\to\infty}P_h(B)$. The subboard comparison identifies the result with the physical saturated limit, and with the same limit for any sequence of short-side surpluses $o(k)$.

At the singular profile the quantitative complex inverse construction applies in the parameter $B$ for $|B-B_0|<c^8/100000$ and $\|w-w_0\|\le c^5/2304$. Thus $W$ is separated from zero and $F(w)=f/l$ is analytic. Uniformly in this disk,
\[
 |BF(w)-B_0F(w_0)|\le2|B-B_0|/c+8\|w-w_0\|/c^2<1/2
\]
for $0\le B_0\le1$ (the looser constant also works for $B_0\le2$). Since $1+B_0 F(w_0)\ge1$, the logarithm and reciprocal have a common analytic branch. Integration of the bounded holomorphic integrand proves analytic extension of $P_\infty$. At real parameters the local solutions agree with the unique limiting profiles. To see real continuity before using local uniqueness, repeat the compactness argument for real $B_j\to B_0$; every subsequential profile limit satisfies the same normalized integral equation and hence equals $w_0$. Real continuity then places the profiles in the local inverse neighborhood. This argument uses $B_j\ge0$; at zero the analytic disk extends the values from the positive side.

## An exact check against the exponential assignment mean

Differentiating the stationary equation at $B=0$ gives $\partial_B w=-f_0g_0$, with $W_0=1-l$, $f_0=-\log W_0$, and $g_0=\log(S(0)/S)$. Thus $-\tau P_h'(0)$ is the integral in $d\xi$ of
\[
 l(1-f_0)/(S W_0)+f_0g_0/W_0^2 .
\]
Using $(f_0g_0/W_0)'=-g_0/W_0^2+f_0/(S W_0)-f_0g_0/W_0^2$ and $\int g_0/W_0^2=\int l/(S W_0)$ reduces this to $\int_0^\tau f_0/S\,d\xi$. For the latter equality integrate $-(1/W_0-1)'g_0$ by parts, since $1/W_0-1=l/W_0$. All boundary terms vanish, also at $S=l$ where $l\log(1/l)\to0$. It follows that
\[
 -P_h'(0)=\frac1\tau\int_0^\tau\frac{-\log(1-l)}{\tau/h+l}\,dl,\qquad
 -P_\infty'(0)=\frac{\operatorname{Li}_2(\tau)}{\tau}.
\]
Independently, the exact expectation $\mathbb E C=\sum_{i+j<k}[(m-i)(n-j)]^{-1}$ has the same limit after multiplying by $m/k$. For the saturated edge sum one may first group by $j$: with $s=(k-j)/k$, the inner row sum divided by $s$ converges uniformly, for $\alpha>1$, to $-\log(1-\tau s)/s$. Boundedness and uniform convergence through $s=0$ follow from the uniformly bounded derivative of $1/(\alpha-x)$ on $0\le x\le1$. Ordinary Riemann convergence then gives the dilogarithm above. This independently tests the sign, spectral normalization, and endpoint of the physical pressure formula.

## Exponential concentration and a count of nearby zeros

Under the actual real tilt $z=-mB$, for every $0<B<1$ the random variable $D_k=m C_{k,m,n}/k$ concentrates exponentially about $-P_\infty'(B)$, when $m/k\to\alpha>1,\ n/k\to1$. Indeed its scaled log moment at a fixed small real $t$ converges to $P_\infty(B-t)-P_\infty(B)$; the centered exponent has zero derivative at $t=0$. Applying the exponential Markov inequality at a sufficiently small $t>0$ or $t<0$ bounds each tail of any fixed positive size by $e^{-\gamma k}$ for some $\gamma>0$ and all sufficiently large $k$.

For a compact real interval inside $0<B<1$, the number of complex zeros, counted with multiplicity, of the physical $F_{k,m,n}(-m\,\cdot)$ in a disk of radius $\rho$ centered on the interval obeys
\[
 \limsup_{k\to\infty}\frac{N_k(B,\rho)}k\le C_\alpha\,\rho^2
\]
for all sufficiently small $\rho>0$, uniformly over the centers of that interval (the constant may also depend on the interval). To see this, center the analytic function by the nonzero factor $\exp[-kP_\infty'(B)(z-B)]/F_{k,m,n}(-mB)$. On $|z-B|=2\rho$, its normalized log modulus is bounded above by $P_\infty(\Re z)-P_\infty(B)-P_\infty'(B)(\Re z-B)+o(1)$ using positivity of the real integrand. The error is uniform by the real Lipschitz estimate and uniform real convergence on compact intervals. The Taylor remainder is at most $2\sup|P_\infty''|\rho^2$. Jensen's formula divides this bound by $\log2$ for the inner disk. All these disks are inside $\Re z>0$ in the $B$-coordinate, where the physical expectation is holomorphic. This count permits sublinear numbers of zeros near the real axis; it does not provide the finite-rank nonvanishing sought in the original conjecture.
