# Density of large endpoints in a perfect difference set

Let $A$ be a set of nonnegative integers in which every positive difference has at most one representation. Write $H_C(N)$ for the number of integers $1\le d\le N$ represented by $y-x=d$ with $x,y\in A$ and $y\le Cd$. In a perfect difference set all these differences exist, and $a_d$ denotes the larger endpoint in the representation of $d$.

**Theorem.** There is a function $S(C)<1$ for $C\ge1$, independent of the ruler, such that
$$
 \limsup_{N\to\infty}H_C(N)/N\le S(C).
$$
For the explicit variational choice below,
$$
 \lim_{C\to\infty}C^{2/3}(1-S(C))=\kappa,\qquad
 \kappa=\frac{|a_1^{\rm Ai}|}{6^{1/3}}=1.2867100949\ldots ,
$$
where $a_1^{\rm Ai}$ is the largest negative zero of the Airy function. In particular, given $\eta>0$, every sufficiently large $C$ and every perfect difference set satisfy
$$
 \liminf_{N\to\infty}\frac1N\#\{1\le d\le N:a_d>Cd\}
 \ \ge\ (\kappa-\eta)C^{-2/3}.
$$
The limit in $N$ is taken at fixed $C$. The constant is sharp for the variational class defined here. Determining the optimal order and constant over integer rulers requires additional information.

## From distinct integer differences to an integral

Fix $C$ and put $S_N=A\cap[0,CN]$, $m_N=|S_N|$. Distinct positive differences give $\binom{m_N}{2}\le\lfloor CN\rfloor$. Put $h=\lfloor N^{3/4}\rfloor$ and form the measure and its interval average
$$
 \mu_N=N^{-1/2}\sum_{a\in S_N}\delta_{a/N},\qquad
 F_N(u)=\frac{\sqrt N}{h}\sum_{a\in S_N}{\bf1}_{[a/N,(a+h)/N)}(u).
$$
The overlap of two unscaled windows at distance $d<h$ has length $h-d$. Each positive $d$ occurs at most once, so
$$
 \|F_N\|_2^2\le\frac{m_Nh+2\sum_{1\le d<h}(h-d)}{h^2}
 =1+\frac{m_N-1}h .
$$
The right side tends to one. The masses $m_N/\sqrt N$ are bounded at fixed $C$. Consequently a continuous test function integrated against $F_N\,du$ or against $\mu_N$ gives values differing by $o(1)$, since $h/N\to0$. On a subsequence realizing the limsup, pass to a further weakly convergent subsequence. The common limit is $f(u)\,du$ with $f\ge0$, $\|f\|_2\le1$, and support in $[0,C]$. This follows by weak compactness in $L^2$ on the fixed interval $[0,C+1]$.

The product measures converge weakly as well, by approximation with finite sums of products of continuous functions on the compact square. The region $0<y-x\le1,\ y\le C(y-x)$ has boundary in finitely many lines, all null for the limiting product measure. Its mass under $\mu_N\otimes\mu_N$ is exactly $H_C(N)/N$, including for rulers containing zero. Define $T_tf(y)=f(y-t)$, extending $f$ by zero on the real line, and set
$$
 J_C(f)=\int_0^1\int_{y\le Ct} f(y)f(y-t)\,dy\,dt,\qquad
 S(C)=\sup_{\substack{f\ge0,\ \|f\|_2=1\\
                        \operatorname{supp} f\subset[0,C]}} J_C(f).
$$
The limit of the counting ratios is $J_C(f)$. Homogeneity and positivity give the upper bound by $S(C)$, also when the limit measure is zero. Cauchy–Schwarz gives $S(C)\le1$.

## An explicit bound for every slope

For an admissible $f$ write $\delta=1-J_C(f)$. The full correlation and the missing part of its domain give
$$
 \delta\ge\frac12\int_0^1\|f-T_tf\|_2^2\,dt,\qquad
 \delta\ge\frac1{2C}\int_0^C y f(y)^2\,dy .
$$
For the first inequality drop the domain restriction using positivity, then expand the squared norm. For the second, dominate $2f(y)f(y-t)$ by the sum of their squares on the accepted region. The second square integrates to at most one, and the first loses exactly $\int (y/C)f(y)^2\,dy$. In particular $\delta>0$.

Put $R=25C\delta/8$. The mass of $f^2$ in $[R,\infty)$ is at most $16/25$. For $0<t\le1$ choose $m=\lfloor R/t\rfloor+1$. Only $y\ge mt>R$ contributes to $\langle f,T_{mt}f\rangle$, which is at most $4/5$ by Cauchy–Schwarz. Telescoping $m$ equal translates of the one-step difference gives
$$
 \|f-T_tf\|_2^2\ge\frac{\|f-T_{mt}f\|_2^2}{m^2}
 \ge\frac{2}{5}\frac{t^2}{(R+t)^2}.
$$
Integration yields $\delta(1+25C\delta/8)^2\ge1/15$. The left side is strictly increasing in $\delta\ge0$, so $1-S(C)$ is at least the unique positive root of the corresponding equality for every $C$. This alone gives a lower bound of order $C^{-2/3}$ with leading coefficient $(64/9375)^{1/3}$.

## A quantitative example at slope two

Every perfect difference set satisfies
$
 \liminf_{N\to\infty}N^{-1}\#\{d\le N:a_d>2d\}\ \ge\ 0.66784 .
$
Even the simpler strict bound $S(2)<1/3$ has a short certificate. Symmetrize the accepted-region indicator to a kernel $K$ with entry $1/2$ on allowed unordered pairs and zero elsewhere. Then $J_2(f)=\langle f,Kf\rangle$ and, for $0\le x\le2$,
$
 (Kv)(x)=\tfrac12\int_{\max(0,x-1)}^{x/2}v(y)\,dy
   +\tfrac12{\bf1}_{x\le1}\int_{2x}^{x+1}v(y)\,dy .
$
Let $v$ interpolate linearly between the following values at $x=0,0.1,\ldots,2$ in order:
$
 1000,\ 886,\ 800,\ 736,\ 686,\ 616,\ 547,\ 522,\ 526,\ 550,\
 588,\ 491,\ 407,\ 333,\ 266,\ 207,\ 159,\ 119,\ 82,\ 43,\ 2 .
$
The margin $v/3-Kv$ is quadratic on each of the forty intervals $[i/20,(i+1)/20]$. If the endpoint, midpoint and endpoint values of one such quadratic are $a,b,c$, its quadratic Bernstein coefficients are $a,2b-(a+c)/2,c$. The smallest of the 120 coefficients is exactly $23/480$, as verified with rational arithmetic by the companion script. For an explicit replay, at $i/10\le x\le(i+1)/10$ the integral from zero to $x$ is the sum of the $i$ complete trapezoids of width $1/10$ plus $(x-i/10)(v(i/10)+v(x))/2$. Thus $Kv/v\le1/3-23/480000$ since $v\le1000$. Weighted Cauchy–Schwarz in the form $2f(x)f(y)\le f(x)^2v(y)/v(x)+f(y)^2v(x)/v(y)$ shows $J_2(f)\le\int f^2 Kv/v$. [Exact certificate and replay](check_endpoint_density.py).

The stronger numerical bound above comes from upper and lower simple kernels. For $C=p/r>1$ divide $[0,C]$ into $n$ cells numbered from zero, of common width $p/(rn)$. A forward cell pair $i<j$ lies inside the admissible region up to boundaries if $p(i+1)\le(p-r)j$ and $p(j+1-i)\le nr$. A necessary condition for a forward pair to meet the region in positive area is $pi<(p-r)(j+1)$ and $p(j-i-1)<nr$. Use the sufficient condition to fill a lower symmetric binary matrix $L$ and the necessary condition to fill an upper matrix $U$. The lower diagonal is zero. An upper diagonal entry is one whenever $pi<(p-r)(i+1)$. Multiplying each by $p/(2rn)$ gives the operators on the span of the normalized cell indicators. These simple kernels bound $J_C$ on nonnegative functions. They vanish on the orthogonal complement of their respective cell indicators, so their largest eigenvalues bracket $S(C)$.

The replay bounds the largest eigenvalue of $L$ from below by the Rayleigh quotient of a positive vector $v$, and that of $U$ from above by $\max_i(Uv)_i/v_i$. It obtains the two test vectors by multiplying the all-ones vector 96 times by the relevant matrix plus a positive integer multiple of the identity. All operations, including outward rounding of the bounds to five decimal places, are exact integer or rational arithmetic. With 8,192 cells the bounds are as follows.

| $C$ | Lower bound on $S(C)$ | Upper bound on $S(C)$ |
|---:|---:|---:|
| $11/10$ | 0.09997 | 0.10025 |
| $3/2$ | 0.22950 | 0.22983 |
| $2$ | 0.33177 | 0.33216 |
| $4$ | 0.55644 | 0.55754 |
| $10$ | 0.74941 | 0.75356 |
| $100$ | 0.91481 | 0.96227 |

Only the upper column gives bounds on fast-difference proportions in actual integer sets. The positive margin below $1/3$ at $C=2$ is also independently reproduced by the smaller 21-knot certificate. Run `python3 check_endpoint_density.py` to reproduce the table and verify the spline coefficients. The script compares its fast matrix multiplication to entrywise multiplication on 180 small matrices.

## Sharp asymptotic in the variational problem

Write $\varepsilon=C^{-1/3}$ and $f(y)=\sqrt{\varepsilon}\,g(\varepsilon y)$. The new functions are nonnegative, normalized in $L^2(\mathbb R)$, and vanish outside $[0,\varepsilon^{-2}]$. Use the unitary Fourier transform with phase $e^{-iz\xi}$. Let $\operatorname{sinc}u=\sin(u)/u$ with value one at zero. Plancherel and the substitution $t=\varepsilon^2s,\ z=\varepsilon y$ on the rejected region give the exact identity
$$
 \frac{1-J_C(f)}{\varepsilon^2}
 =
 \int_{\mathbb R}\frac{1-\operatorname{sinc}(\varepsilon\xi)}{\varepsilon^2}
       |\widehat g(\xi)|^2\,d\xi
 +\int_0^{\varepsilon^{-2}}\int_{z>s}g(z)g(z-\varepsilon^3s)\,dz\,ds .
 \tag{1}
$$
Indeed, the unrestricted average correlation at shifts $\varepsilon t$ has Fourier multiplier $\int_0^1\cos(\varepsilon t\xi)\,dt$. Both terms in (1) are nonnegative.

For a fixed normalized nonnegative $g\in C_c^\infty(0,\infty)$ the first term tends to $\|g'\|_2^2/6$. This uses $1-\operatorname{sinc}u=\int_0^1(1-\cos(tu))\,dt\le u^2/6$. The second integrand vanishes for $s>\sup\operatorname{supp}g$. Strong continuity of translations and Cauchy–Schwarz give its limit $\int_0^\infty z g(z)^2\,dz$. Thus the limiting upper bound for the infimum of (1) is the infimum of the sum of this kinetic energy and the linear potential over compactly supported tests.

For the lower bound let $\varepsilon_j\downarrow0$ and choose functions whose scaled losses differ from the respective infima by $o(1)$. The preceding fixed test bounds their losses by a common $K$. The elementary moment estimate gives $\int z g_j^2\,dz\le2K$. The continuous multiplier $1-\operatorname{sinc}u$ is positive off zero, is asymptotic to $u^2/6$ at zero, and tends to one at infinity. It therefore dominates a positive constant times $\min(u^2,1)$. Equation (1) implies, for $L\le\varepsilon_j^{-1}$,
$$
 \int_{|\xi|\ge L}|\widehat g_j|^2\,d\xi\ \ll\ K/L^2 .
$$
The sequence is tight in position by its moment and tight in frequency by this estimate, handling finitely many small $j$ separately. It is relatively compact in $L^2$ by the Fourier compactness criterion. Equivalently, split the Fourier formula for small translations at $L$ and apply the Kolmogorov–Riesz theorem. Pass to $g_j\to g$ strongly in $L^2$, preserving nonnegativity, unit squared norm, and support in the positive half-line. [R. L. Pego, *Compactness in L² and the Fourier transform* (1985), pp. 252–254](https://doi.org/10.2307/2044522).

On each bounded frequency interval the multipliers converge uniformly to $\xi^2/6$. Strong convergence and increasing these intervals give the kinetic liminf $\|g'\|_2^2/6$ as a lower bound. In particular $g\in H^1(\mathbb R)$ and its restriction to $(0,\infty)$ has zero trace at the origin. On each $s\in[0,R]$, the product $g_j(\cdot)g_j(\cdot-\varepsilon_j^3s)$ converges to $g^2$ in $L^1$, uniformly in $s$. Its norm difference is at most $2\|g_j-g\|_2+\sup_{|v|\le\varepsilon_j^3R}\|T_vg-g\|_2$. Discard $s>R$ by positivity, integrate, and send $R$ to infinity. The potential liminf is at least $\int z g^2\,dz$. These two estimates bound the scaled liminf from below by the bottom of the Dirichlet form on the positive half-line.

To evaluate that bottom, put $G(z)=\operatorname{Ai}(6^{1/3}(z-\kappa))$ for $z\ge0$, where $\kappa=|a_1^{\rm Ai}|/6^{1/3}$. Then $G(0)=0$, $G>0$ inside the half-line, and $-G''/6+zG=\kappa G$. For smooth compactly supported real $v$ inside the half-line, integration by parts gives
$$
 \int_0^\infty \bigl(|v'|^2/6+(z-\kappa)v^2\bigr)\,dz
  =\tfrac16\int_0^\infty G^2 |(v/G)'|^2\,dz\ge0 .
$$
The lower bound extends to $H_0^1$ functions of finite first moment by cutoff and approximation. The Airy solution has a simple zero at the origin and decays exponentially at infinity together with its derivative. Smooth cutoffs of $G$ away from zero and infinity converge in the form norm and can be kept nonnegative. Their normalized form values tend to $\kappa$. These cutoffs give the matching upper bound in (1), proving the stated limit. [NIST DLMF, Airy differential equation](https://dlmf.nist.gov/9.2), [asymptotics](https://dlmf.nist.gov/9.7), [zeros](https://dlmf.nist.gov/9.9).

## Slopes just above one

The same relaxation determines the leading bound for fast endpoints when the allowed relative excess $s=C-1$ is small:
$
 S(1+s)=\frac{\sqrt{s}}{\pi}+O(s) \qquad (s\downarrow0).
$
For $C=1$ the admissible region has planar measure zero. For $0<s<1$ rewrite its inequalities in terms of the smaller endpoint $x$ as $0\le x\le s$ and $(1+s)x/s\le y\le1+x$. Put $x=su$, $g(u)=\sqrt{s}\,f(su)$ on $[0,1]$, and $h(y)=f(y){\bf1}_{[s,1]}(y)$. Then $\|g\|_2^2+\|h\|_2^2\le1$, since these functions use disjoint pieces of $f$ up to a null endpoint. Exactly,
$
 J_{1+s}(f)/\sqrt{s}=\int_0^1 g(u)\int_{(1+s)u}^{1+su} f(y)\,dy\,du .
$
Replacing the inner integral by $\int_u^1 h(y)\,dy$ has uniform absolute error at most $3\sqrt{s}$. To see this, trim $y<s$ and $y>1$, and account for the strip from $u$ to $(1+s)u$. Each affected interval has length at most $s$, so contributes at most $\sqrt{s}\|f\|_2$. Integrating the error against $g$ preserves that bound since $\|g\|_1\le1$.

The adjoint Volterra integration operator $Vh(u)=\int_u^1h(y)\,dy$ has $L^2[0,1]$ norm $2/\pi$. Thus $\langle g,Vh\rangle\le(2/\pi)\|g\|_2\|h\|_2\le1/\pi$. For the reverse bound take $f(su)=s^{-1/2}\cos(\pi u/2)$ on $0\le su\le s$, $f(y)=\sin(\pi y/2)$ on $s<y\le1$, and zero elsewhere. Before normalization its squared norm is $1-O(s^3)$, since both untrimmed singular vectors have squared norm $1/2$. The identity $V(\sin(\pi\,\cdot/2))(u)=(2/\pi)\cos(\pi u/2)$ gives $\langle g,Vh\rangle=1/\pi+O(s^{3/2})$, so the same uniform estimate supplies the matching bound with absolute error $O(s)$ for $S(1+s)$. This proves the small-slope asymptotic for the relaxation and hence an upper bound on the frequency in every integer ruler. [Classical Volterra norm](https://doi.org/10.1216/jiea/1181074282).

## Growing slopes at every cutoff

The constant $\kappa$ gives a uniform integer estimate when the slope increases with the cutoff. For any real $C=C_N\to\infty$ with $C^3\log C=o(N)$, every sequence of finite Sidon rulers satisfies
$$
 H_C(N)/N\ \le\ 1-(\kappa-o(1))C^{-2/3}.
$$
Consequently for every fixed $0<\alpha<1/3$ and every sufficiently large cutoff $N$, a perfect difference set has at least $(\kappa-o(1))N^{1-2\alpha/3}$ distinct $d\le N$ with $a_d>d^{1+\alpha}$. The error is uniform in the ruler. For example, taking $C=(N/(\log N)^2)^{1/3}$ gives at least $(\kappa-o(1))N^{7/9}(\log N)^{4/9}$ indices with $a_d>d^{4/3}/(\log d)^{2/3}$, discarding the bounded range where $d/(\log d)^2$ is undefined or fails to increase. The earlier nearly quadratic lower bounds address the size of individual exceptionally large endpoints.

Here is a finite comparison with the same integral as before. Fix $0<\eta\le1$, set $C'=(1+\eta)C$, and take an integer $h\ge1$. Let $S=A\cap[0,CN]$, $m=|S|$, and $N'=N+h$. Smooth the marks of $S$ with windows $[y/N',(y+h)/N')$ and multiplier $\sqrt{N'}/h$ to obtain $F$. As above $\|F\|_2^2\le1+(m-1)/h$. Its support is contained in $[0,C']$ since $CN+h\le C'(N+h)$.

If $d=y-x\le N$ and $y\le Cd$, consider points $x+u,y+v$ for $0\le u,v<h$. Their difference is positive, at most $N'$, and their upper endpoint is at most $C'$ times their difference whenever
$
 d>\frac{(C'+1)h}{C'-C}.
$
Indeed their unscaled difference is greater than $d-h$, and their upper endpoint is at most $Cd+h$. Each qualifying pair contributes its entire window-product mass $1/N'$ to $J_{C'}(F)$. All other contributions are nonnegative, and the number of excluded positive integer $d$ is at most the displayed threshold. Homogeneity of $J_{C'}$ therefore gives
$
 H_C(N)\le\frac{(C'+1)h}{C'-C}
       +(N+h)\bigl(1+(m-1)/h\bigr)S(C').
$
To control the finite errors, write $\delta=1-H_C(N)/N$ and $u=m/h$. We may assume $\delta\le 2\kappa C^{-2/3}$ since larger deficits already suffice. Choose $\eta\downarrow0$ slowly and integers $h$ such that
$$
 \sqrt N\, C^{5/6}\sqrt{\log C}=o(h),\qquad
 h=o(\eta N C^{-2/3}).
$$
Such choices exist since $C^3\log C=o(N)$. In particular $N'\sim N$. The lower bound on the window-product mass just proved gives $J_{C'}(F)\ge 1-\delta-O(h/(\eta N))$. With $\|F\|_2^2\le1+u$, the first-moment inequality above, now applied homogeneously, yields
$$
 \int_0^{C'}xF(x)^2\,dx
 \le2C'\bigl(\|F\|_2^2-J_{C'}(F)\bigr)
 \ll C(u+C^{-2/3}).
$$
Cauchy–Schwarz on $[0,1]$ and its weighted version on $[1,C']$ now bound the number of smoothed marks:
$$
 \frac m{\sqrt{N'}}=\int F
 \ll\sqrt{1+u}+\sqrt{C\log C}\sqrt{u+C^{-2/3}} .
$$
Put $a=\sqrt{N'}/h$ and $b=a\sqrt{C\log C}$. The choice of $h$ gives $a=o(C^{-2/3})$ and $b=o(C^{-1/3})$. Dividing the preceding bound by $h/\sqrt{N'}$ yields
$$
 u\ll a+b C^{-1/3}+(a+b)\sqrt u .
$$
Absorbing the last term using the elementary quadratic inequality gives $u=O(a+bC^{-1/3}+(a+b)^2)=o(C^{-2/3})$. The finite comparison with $S(C')$ therefore has normalized error $o(C^{-2/3})$. Apply its Airy asymptotic and $C'/C\to1$.

For comparison, directly inserting the elementary bound $m\le1+\sqrt{2CN}$ with $h\asymp\sqrt\eta\,N^{3/4}C^{1/4}$ gives the same conclusion for $C^{11/3}=o(N)$. The first-moment estimate removes that more restrictive hypothesis by bounding the actual population of a ruler which nearly attains the proposed proportion.

## Relation to Erdős 1194

Erdős 1194 asks how rapidly the larger endpoint must grow. The problem discussion includes substantially larger lower bounds along infinitely many individual differences, including a logarithmic refinement by Lech Mazur. Here the threshold is linear and the conclusion counts a positive proportion in the limit inferior over cutoffs, with a quantified loss as the slope increases. Cilleruelo and Nathanson's construction transfers dense Sidon sets to perfect difference sets. The companion W96 note treats fast subsequences, endpoint sums and constructions. [Erdős 1194 discussion](https://www.erdosproblems.com/forum/thread/1194), [Cilleruelo and Nathanson (2008)](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/combinatorica.pdf), [companion note](../two-stride/PERFECT-GAP-FREQUENCY.md).

This is an ordinary mathematical proof with a second reading of the scaling, tightness, boundary trace and variational constant. The endpoint theorem and limiting argument have no Lean kernel receipt in this packet.
