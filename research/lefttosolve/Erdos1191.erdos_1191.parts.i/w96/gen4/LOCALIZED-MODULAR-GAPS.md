# Local realization of small gaps in polynomially regular perfect difference sets

Write $G_P(H,T;m,r)$ for the number of positive integers $g\le H$, $g\equiv r\pmod m$, realized as $v-u$ with $u<v$ in $P\cap[0,T]$. In a Sidon set every positive difference has at most one realizing pair. These finite counts distinguish perfectness, which only prescribes an eventual representation, from localization of that representation.

## A uniformly late family of representations

Given any infinite Sidon sequence $A$, finite Sidon prefix $F$, nondecreasing unbounded integer function $T(H)$, rational $0<b\le1/4$, and $\varepsilon>0$, there is a perfect difference set $P$ with prefix $F$ and the polynomial residue regularity in [the metric dilation theorem](METRIC-DILATION.md), such that $L(P)=bL(A)/\sqrt\alpha$ for some $2<\alpha<2+\varepsilon$. For every fixed $0<\theta<1/2$, uniformly for all $m\le H^\theta$ and all $r$,
$$
G_P(H,T(H);m,r)\le (2b+o(1))\,H/m.\tag{1}
$$
In particular, conditional on positive critical lower limit being possible, a positive example remains possible within this restricted class, with arbitrarily small fixed right-hand coefficient. The limit of its density also decreases with $b$.

Start with the metric dilation $B$ of $A$. In the [two-arc perfect difference construction](PERFECT-DIFFERENCE-OVERLAP.md), take the main arc $I$ centered at $1/2$ of width $b$ and the insertion arc $J$ centered at zero of width $j=(1-b)/3$. The mixed-sum arc has center $1/2$ and width $j+b$, while the same-type arcs have center zero and widths $2b$ and $2j$. They are disjoint from the mixed arc since $3j+b=1$ and $3b+j\le1$; the arcs are open. For a gap $g$, two $J$-marks are available at circle distance $\|g\beta\|<j$, and a main mark followed by a $J$-mark is available at distance $\|g\beta\|>1/2-(j+b)/2=j$. The irrational multiplier $\beta$ and rational $j$ rule out equality. These are precisely the arc incidences used in the two cases of the repair construction. All finite conflict deletions, protection of earlier witnesses, and freedom to postpone each insertion therefore apply with these widths. A sufficiently small multiplier interval puts the prescribed marks in $J$. The metric residue-selection argument applies to an arc of any fixed width, and gives $P(x)/B(x)\to b$ with uniform residues after sparse repair.

Require additionally that for each $\zeta>0$ there is $c_{\beta,\zeta}>0$ with $\|k\beta\|\ge c_{\beta,\zeta} k^{-1-\zeta}$ for every $k\ge1$. Almost every multiplier satisfies this: the sets where $\|k\beta\|<k^{-1-\zeta}$ have summable measures on $[0,1]$. Intersect over rational positive $\zeta$ and remove rational multipliers. This preserves the other full-measure conditions.

For $m\le H^\theta$ a progression $g\equiv r\pmod m$ in $[1,H]$ has $n=H/m+O(1)$ terms. For each fixed nonzero integer frequency $h$, its average $e(h\beta g)$ has modulus at most $1/(2n\|hm\beta\|)\ll_{h,\beta,\zeta}m^{2+\zeta}/H$. Choose $\zeta$ so $(2+\zeta)\theta<1$. Uniform approximation by trigonometric polynomials, then continuous upper and lower bounds for an arc indicator, shows that $(2b+o(1))H/m$ terms of each progression have $\|\beta g\|<b$, with uniform error. Differences of two main marks can only have phases in this arc.

Put $h(x)=\min\{k\ge1:T(k)\ge x\}$ and take the permissible edit budget $\omega(x)=1+\min(\sqrt{B(x)},\log(2+h(x)))$. This tends to infinity. Through $T(H)$ there are $o(\log(2+H))$ exceptional marks outside the main selection, since $h(T(H))\le H$. Each exceptional mark can take part in at most $O(\sqrt H)$ positive gap values $\le H$: its partners are in an interval of length $2H$, and $t$ Sidon marks there give $\binom t2\le 2H$ distinct positive differences. Thus at most $o(\sqrt H\log(2+H))=o(H/m)$ possible gap values need be added outside the arc in any of the tested progressions. This gives (1). The edit budget also preserves rank-cutoff residue regularity as in the metric dilation theorem.

## A density-dependent lower bound for localized multiples

Suppose $P$ is an infinite Sidon set with critical lower limit $c>0$ and the polynomial relative residue equidistribution for $m\le N^\gamma$ at every $\gamma<2/5$. Fix $0<\delta<1$ and $0<\theta<\min(1/5,(1-\delta)/2)$. Then, uniformly for $m\le H^\theta$,
$$
G_P(H,H^{1+\delta};m,0)\ge(c^2\log(1+\delta)/8-o(1))\,H/m.\tag{2}
$$

Let $K=\lfloor H^\delta\rfloor$. In each block $((j-1)H,jH]$, $1\le j\le K$, let $v_{j,r}$ count the marks of residue $r$. Choose $2\theta<\gamma<2/5$. Since $P(H)\gg\sqrt{H/\log H}$, all $m\le H^\theta$ are covered by rank-cutoff equidistribution at every $jH$ for large $H$. Counting zero or omitting it changes counts by at most one. For each fixed $c'<c$ the cumulative counts of every residue through $jH$ therefore dominate $c' f(jH)/m$, uniformly, where $f(x)=\sqrt{x/\log x}$.

Take $s_0=0$ and $s_j=f(jH)$ for $j\ge1$. The increments $d_j=s_j-s_{j-1}$ are positive and decreasing for large $H$, since $f''(x)=(3-(\log x)^2)/(4x^{3/2}(\log x)^{5/2})$ and $f(H)\ge H f'(H)$. In general, cumulative domination $\sum_{j\le k}v_j\ge a s_k$ implies $\sum_{j\le K}v_j^2\ge a^2\sum_{j\le K}d_j^2$. Indeed summation by parts gives $\sum (v_j-a d_j)d_j\ge0$; expand $\sum(v_j-a d_j)^2\ge0$. Also
$$
\sum_{j=1}^K d_j^2\ge \frac H4 (1-o(1))\sum_{j=1}^K\frac{1}{j\log(jH)}
=\frac H4\bigl(\log(1+\delta)-o(1)\bigr).
$$
Here $d_j\ge Hf'(jH)$, and integral comparison evaluates the decreasing harmonic-logarithmic sum. Summing the square-energy bound over the $m$ residues gives $\sum_{j,r}v_{j,r}^2\ge (c'^2\log(1+\delta)/4-o(1))H/m$. Every within-block pair of the same residue realizes a distinct positive multiple of $m$ below $H$. Subtract the total mark count from the square sum and divide by two. Sidon uniqueness also gives $P(H^{1+\delta})\le1+\sqrt{2H^{1+\delta}}=o(H/m)$ for the stated range of $m$. Let $c'$ increase to $c$ to obtain (2).

## Every signed residue with a shorter realization window

The constructed $P$ can be chosen to have the following quantitative property for each $\eta,s>0$ with $\eta+s<2/5$: the relative error in the residue counts at rank $N$ is $O_{P,\eta,s}(N^{-s})$ uniformly for $m\le N^\eta$. For the dilation this follows from the power-subsequence argument at the end of [the metric proof](METRIC-DILATION.md). For the independent arc selection use upper and lower convolutions with smoothing width $N^{-2}$ as there. The Fourier coefficient sum is $O(\log(2N))$. The fourth mean on a full period for a set of $K$ Sidon marks is at most $2/K^2$ at every nonzero frequency. Thus the fourth mean of the arc error in each residue group of size $K\asymp N/m$ is $O(K^{-2}\log^4(2N))$. After summing over $r$ and $m\le M$ the cost is $O(M^4N^{-2}\log^4(2N))$. Applying Markov at power subsequences and interpolating exactly as for the dilation gives relative error $O(N^{-s})$ when $5s+4\eta<2$. This includes $s+\eta<2/5$. Intersect the full-measure conditions over countably many rational exponents, using slight slack for arbitrary real exponents. Repairs of $o(\sqrt{B(x)})$ marks cost relative error $o(B(x)^{\eta-1/2})$. The group estimate also holds for $m=1$, giving $P(x)=bB(x)(1+O(B(x)^{-s}))$. Thus replacing $bB(x)$ by $P(x)$ in the expected count preserves the residue error at its own rank cutoffs.

Now assume this quantitative property, choose $\theta,\delta>0$ with $\theta+\delta/(1+\delta)<1/5$, and put $m\le H^\theta$. For **every** residue $d\bmod m$ one has
$$
G_P(H,H^{1+\delta};m,d)\ge(c^2\log(1+\delta)/8-o(1))\,H/m.\tag{3}
$$
The error is uniform over $m,d$. Choose $\eta>2\theta$ and $s>2\delta/(1+\delta)$ with $\eta+s<2/5$. Temporarily ignore the first $n_0=\lceil H^{\theta/\eta}\rceil$ positive marks. This is $o(\sqrt{H/\log H})$, so the remaining counts through every $jH$ still dominate $c'f(jH)$ for any $c'<c$. All rank cutoffs used from this point have $m\le N^\eta$.

Let $v_j$ count the remaining marks in block $j$. Split it by increasing rank into $l$ consecutive groups with sizes differing by at most one, for any fixed $l\ge2$. For every such group of size $u$ in block $j$, each of its residue counts equals $u/m+O(E_j/m)$ with $E_j=(jH)^{(1-s)/2}$, by taking differences of the two rank-prefix estimates and using $P(jH)\ll\sqrt{jH}$. For any earlier group of size $u$ and later group of size $v$, the number of ordered choices with later residue minus earlier residue equal to $d$ is $uv/m+O(E_j^2/m)$: translate one residue list by $d$, take the scalar product, and use that both error lists sum to zero. The resulting gap is always positive and at most $H$. Summing products over distinct ordered groups in their increasing order gives at least $(1-1/l)v_j^2/2-O(l)$ before division by $m$, since the sum of their squared sizes is at most $v_j^2/l+l$. Each realized gap contributes at most once globally.

For fixed $l$ the total error is $O_l((K+\sum_{j\le K}E_j^2)/m)=o(H/m)$: the sum is $O(H^{1-s+\delta(2-s)})$ and the exponent is below one. Apply the square-energy bound to $v_j$, then send $l\to\infty$ and $c'\uparrow c$. This proves (3) with the orientation of each residue preserved. In particular, summing the necessary count over multiples $m\le H^\theta$ grows on the same $H\sum_{m\le H^\theta}1/m$ scale as the elementary capacity $\sum_m\lfloor H/m\rfloor$. These estimates by themselves give a constraint on $c$, while (1) rules out a density-independent positive proportion even in the residue-regular perfect subclass if positive examples exist.

## Quadratic dependence on the surviving lower limit

The quadratic power of $c$ in (2) and (3) is necessary if any positive example exists. Fix an input $A$ with $L(A)>0$ and let $\lambda$ range through arbitrarily large generic real multipliers. For each fixed prefix and each $T$, the following construction gives $L(P)=L(A)/\sqrt\lambda$ and
$$
G_P(H,T(H);m,r)\le (2/\lambda+o(1))H/m
$$
uniformly in the same range $m\le H^\theta$, $\theta<1/2$. At $m=1$ the sharper coefficient $1/\lambda$ holds. Thus these upper coefficients are respectively $2(L(P)/L(A))^2$ and $(L(P)/L(A))^2$. All the quantitative rank estimates used for (3) are retained.

First, the two-frequency variant uses $b_i=\lfloor\lambda a_i\rfloor$ and an independent quarter-arc repair multiplier $\beta$. Every main gap must satisfy both $\|g/\lambda\|<1/\lambda$ and $\|g\beta\|<1/4$. For almost every $\lambda>2$, $1/\lambda$ satisfies the Diophantine inequalities above, by absolute continuity under reciprocal change of variables on bounded intervals away from zero. After fixing such a $\lambda$, for almost every $\beta$ every $h/\lambda+k\beta$ with integers $(h,k)\ne(0,0)$ satisfies those same inequalities (for $k=0$ use $1/\lambda$, and for $k\ne0$ an affine change of variable). The geometric-sum argument applied to each integer character gives uniform joint distribution in the two-dimensional torus on all the tested progressions. The permitted rectangle has area $(2/\lambda)(1/2)=1/\lambda$. Sparse repair leaves this bound intact and $L(P)=L(A)/(4\sqrt\lambda)$. Exactly $\lambda=2$ still preserves Sidon uniqueness, but the dilated sequence there is even, and its residues do not have the asserted uniformity. The generic statements use open multiplier intervals with $\lambda>2$.

For the sharper constants above, choose $\lambda>8(1+\max(F\cup\{0\}))$ and take
$$
b_i=\left\lfloor\lambda(a_i+1/2)+1/2\right\rfloor,\qquad \beta=1/\lambda.
$$
Write $B=\{b_i\}$ and choose $\lambda$ irrational in a full-measure subset of any allowed bounded interval. The new integer marks are strictly increasing and Sidon by the equal-sum rounding argument. Their critical lower limit is $L(A)/\sqrt\lambda$ by the counting-cutoff formula with a fixed translation. For residue equidistribution, the arc tested at modulus $m$ for $\{\lambda a_i/m\}$ now has a common shift depending on $\lambda$. The smoothed Fourier upper bound in the metric theorem holds pointwise for *every* arc location, using the absolute values of its coefficients. Consequently the same fourth-moment estimate and all the stated rates hold for this affine rounding.

All phases $\beta b_i$ lie in the open arc $I$ centered at $1/2$ with width $1/\lambda$. Indeed $b_i-\lambda(a_i+1/2)$ has absolute value less than $1/2$, as irrationality excludes half-integer ties. These phases visit every subarc infinitely often: almost every $\lambda$ gives uniform distribution of $\{\lambda a_i\}$ by the elementary metric Fourier argument, and centering the rounding error maps uniform fractional parts to uniform points of $I$. Use $J$ centered at zero with width $j=(1-1/\lambda)/3$. The large multiplier puts $F$ in $J$. The arc separations and repair cases proved above apply as $1/\lambda<1/4$. The exceptional gap boundary $\|g/\lambda\|=j$ would imply $3g\pm1$ is an integer multiple of the irrational $\lambda$ with nonzero coefficient, which is impossible. Thus every main mark is eligible for the construction, and only the sparse repairs and finitely many initial edits change $B$. In particular $P(x)=B(x)+o(\sqrt{B(x)})$ and $L(P)=L(A)/\sqrt\lambda$.

Require also that $1/\lambda$ satisfy the full-measure Diophantine conditions. Main gaps satisfy $\|g/\lambda\|<1/\lambda$, giving the coefficient $2/\lambda$ in every progression by (1)'s geometric-sum argument. For the total count each main gap $g\le H$ arises from a positive input gap $a_j-a_i<(H+1)/\lambda$. The input is Sidon, so at most one main pair can realize each such input gap. This gives at most $(H+1)/\lambda$ main gaps altogether. Exceptional marks have the same negligible cost as in (1). In particular a universal lower bound for the localized fraction of the form $f(c)$ with $f(c)/c^2\to\infty$ as $c\downarrow0$ would contradict this family under the positive-example assumption, provided it applies with the same residue and realization cutoff quantifiers.

## One sufficient local deficit

For example take $\theta=1/20$ and $\delta=1/10$. By (3) and the reduction to the residue-regular perfect class, it would suffice to show that each member of that class with the stated quantitative rank errors has arbitrarily large $H$ on which $mG_P(H,H^{11/10};m,d)/H$ tends to zero for some $m\le H^{1/20}$ and some residue $d$. No such local deficit has been proved here.
