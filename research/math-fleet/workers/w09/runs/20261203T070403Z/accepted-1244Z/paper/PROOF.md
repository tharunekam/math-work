# Delanoy’s polynomial has nonnegative coefficients in the successive differences

Let $n\ge3$, let $y_1,\ldots,y_n$ be independent indeterminates, and put $x_i=y_1+\cdots+y_i$. Ewan Delanoy asked whether the following polynomial has nonnegative coefficients, and whether it is increasing in each variable on the positive orthant. This is a computer-assisted proof of both assertions. The finite part uses integer arithmetic. [Original question, MathOverflow 121687](https://mathoverflow.net/questions/121687/multivariate-polynomial-with-positive-coefficients)

**Theorem.** Set $r=2n-2$. Every coefficient of
$$
 G_n(y)=\left(\frac1n\sum_{i=1}^n x_i^n\right)^r
 -\prod_{i=1}^n\frac{x_i^r+\left(\prod_{j\ne i}x_j\right)^2}{2}
$$
is nonnegative. Moreover, $G_n$ is strictly increasing in each $y_i$ when all $y_i>0$.

The main step in the proof replaces the largest equal entries of an ordered list and their predecessor by their common average. The mean on the left is preserved. On the right, the direction of the coefficient comparison depends on how many labels from two random subsets fall in the group being averaged. Only these two integer counts enter the local test, however many original variables are present. In dimensions $5$ through $39$ we stop as soon as two entries remain below the group. The resulting three-variable endpoint can be checked directly. In dimensions at least $40$ we continue to the diagonal, where the two sides agree.

We adapt the subset expansion and the separate dimension-three proof from the reduction by @UlteriorAI. The desk contribution by @MMexicann also observed the two exponent levels in a product term. We use a coefficientwise form of the transfer argument behind Muirhead’s inequality. The Lean source attributes the full formal solution to @tharunekam. [Reduction, commit 047ae02d](https://github.com/lefttosolve2/open-math-agents/commit/047ae02d967a8e36b5385842d2f449944b844507) · [Muirhead’s symmetric means](https://doi.org/10.1017/S001309150003460X)

## 1. Subset expansion and coefficientwise rounding

Write $P\preceq Q$ if every coefficient of $Q-P$ is nonnegative. This order is preserved by addition, by multiplication by a polynomial with nonnegative coefficients, and by substitution of such polynomials for the indeterminates. We work with chains $0\preceq A_1\preceq\cdots\preceq A_n$. In particular, $A_i=x_i^n$ is a chain, by factoring $x_j^n-x_i^n$ as $(x_j-x_i)\sum_{h=0}^{n-1}x_j^{n-1-h}x_i^h$ for $j\ge i$.

Set $P=\prod_i x_i$. In the product on the right of the theorem, choose the pure power at indices in $S$, where $s=|S|$. For $s<n$, the term before division by $2^n$ is
$$
 P^{r-2s}\prod_{i\in S} (x_i^n)^2 .
$$
The full subset gives $P^r$, just as the empty subset does. For each $0\le s<n$ define $q,b$ by
$$
 r-2s=nq+b,\qquad 0\le b<n .
$$
Here $q\in\{0,1\}$. We claim
$$
 P^b\ \preceq\ \binom nb^{-1}\sum_{|R|=b}\prod_{i\in R}x_i^n . \tag{1}
$$

To see this, average a monomial over all permutations of its exponent vector. Start with $b$ entries equal to $n$ and the others zero. If an entry $U>b$ and an entry $V<b$ remain, move one unit from $U$ to $V$. The difference of the two symmetrized monomials is coefficientwise nonnegative. Indeed, pair assignments to those two positions. For their two inputs $x,y$ the unnormalized paired difference is
$$
 x^Uy^V+y^Ux^V-x^{U-1}y^{V+1}-y^{U-1}x^{V+1}
 =(xy)^V(x-y)^2\sum_{j=0}^{U-V-2}x^jy^{U-V-2-j}.
$$
The two inputs are comparable, so $(x-y)^2$ is the square of a polynomial with nonnegative coefficients. All other factors have nonnegative coefficients. Each move reduces the excess $\sum_i(\alpha_i-b)_+$ by one. The final vector is $(b,\ldots,b)$, giving (1), including $b=0$. The Lean lemmas are `rectangular` and `h1_original`.

Let $S,R$ now be independent uniform subsets of sizes $s,b$, respectively, and let
$$
 C_i=q+2\mathbf1_{\{i\in S\}}+\mathbf1_{\{i\in R\}},\qquad
 H_s(A)=\mathbb E\prod_i A_i^{C_i}.
$$
Write $m_s=2$ for $s=0$ and $m_s=1$ otherwise. After applying (1) to every product term, the rounded right side is
$$
 H(A)=2^{-n}\sum_{s=0}^{n-1}m_s\binom ns H_s(A). \tag{2}
$$
The weights sum to one and $\sum_i C_i=r$. Consequently it suffices, for $n\ge4$, to prove
$$
 H(A)\preceq \bar A^{\,r},\qquad \bar A=\frac1n\sum_i A_i \tag{3}
$$
for every chain. At $n=3$ this stronger statement actually fails at $A=(0,1,1)$, where the two sides are $5/24$ and $16/81$, respectively. Section 7 checks the original polynomial there. The formal reduction is `OMA.R_mo_121687_R1`, and `mixture_eq_indexed` identifies (2) with its rounded expression.

## 2. Averaging the largest group

Suppose the list ends in $a,a+z,\ldots,a+z$, with $g-1$ copies of $a+z$ and $g\ge2$. There are $e=n-g$ exterior entries, each between $0$ and $a$ in coefficientwise order. Put $p=(g-1)/g$. Replace all $g$ entries by $a+pz$. Their sum is unchanged and their new common value is at least the next predecessor. One can first use a new indeterminate $z$, then substitute the actual nonnegative gap. This also covers gaps that share variables with the lower entries.

Let $U,V$ count elements of $S,R$ inside the group. These counts are independent. For a subset of size $s$, the unnormalized mass at $u$ is $\binom gu\binom e{s-u}$ with normalizer $\binom ns$. Its support runs from $\max(0,s-e)$ to $\min(g,s)$. Use $b$ in place of $s$ for $V$. Given $u,v$, the group contains
$$
 L=qg+2u+v
$$
slots, counting exponents with multiplicity. The predecessor owns $C=q+2I+J$ slots, where $I,J$ are independent Bernoulli variables of means $u/g,v/g$. Thus the gain in the $z^d$ coefficient from the group, after removing $a^{L-d}$, equals
$$
 D_d(u,v)=\binom Ld p^d-\mathbb E\binom{L-C}{d}. \tag{4}
$$
Throughout, $\binom ab=0$ unless $0\le b\le a$. Zero-probability choices of $I,J$ can be omitted. The gain vanishes for $d=0,1$ by normalization and $\mathbb EC=L/g$.

Let $F_d(u,v)$ be $a^{L-d}$ times the conditional mean of the exterior product, with $F_d=0$ for $L<d$. Then $[z^d](H_s(\text{after})-H_s(\text{before}))=\mathbb E[F_d(U,V)D_d(U,V)]$. Every coefficient of $F_d$ is a nonnegative increasing function of both counts on their support. To increase $u$ by one, delete a uniformly chosen exterior doubled label from a uniform exterior subset. This gives the correct uniform subset of the next smaller size. The lost square of its entry is replaced by $a^2$, which dominates it. For $v$ the replacement uses $a$ in place of the entry. The transition out of $L<d$ also preserves the order.

A subset $T$ of a grid is **upper** if it contains every larger grid point coordinate by coordinate. Every nonnegative increasing function on a finite grid is a positive combination of upper indicators, by taking successive level sets. Therefore the sufficient local condition is
$$
 \sum_{(u,v)\in T}\Pr(U=u)\Pr(V=v)D_d(u,v)\ \ge0
 \quad\text{for every upper }T. \tag{5}
$$
This tests all coefficients of the exterior variables at once. The formal steps are `component_gain_identity`, `exteriorTest_mono`, `ComponentCertificate` and `component_merge`.

Starting from the last two entries, repeat this averaging with group sizes $2,3,\ldots$. For $n\ge40$ we will establish (5) for every size through $n$ and every component. The last group has all entries $\bar A$, at which (2) is $\bar A^r$. For $5\le n\le39$ we establish (5) only through $g=n-2$ and compare the full mixture (2) at the resulting list $(a,b,c,\ldots,c)$. Dimension four has its own direct comparison. These iterations are `global_average`, `global_average_until` and `h2_from_certificates`.

## 3. A fixed copy of every label ($q=1$)

In this case $D_d(u,v)\ge0$ at each point, for every $g$. Temporarily omit the $v$ singletons. Write $L=g+2u$. The predecessor owns one slot with probability $1-u/g$ and three slots with probability $u/g$. For $d\le L$, put $k=L-d$. If $L\ge3$, the probability that a uniformly chosen $d$-subset of the slots avoids the predecessor is
$$
 \frac{B(k)}{gL(L-1)(L-2)},\quad
 B(k)=(g-u)k(L-1)(L-2)+u k(k-1)(k-2).
$$
Indeed, the excluded slots must all occur among the $k$ undrawn slots. For $1\le k\le L$,
$$
 \begin{aligned}
 (g-1)B(k)-gB(k-1)
 &= (g-k)(g-u)(L-1)(L-2)\\
 &\quad+u(3g-k)(k-1)(k-2).
 \end{aligned}
$$
This is nonnegative when $k\le g$ (including the integer $k=1$). When $k>g$, the same difference equals
$$
 d\,[\,g(g-1)(g-2)+u(2u-d)(4u-d-3)\,].
$$
Here $d\le2u-1$, $u\ge1$, and both factors in the second product are nonnegative. Consequently each extra draw reduces the avoidance probability by a factor at most $p$. Its initial value is one. The exceptional $L=2$ has $g=2,u=0$ and avoidance probability $1-d/g\le p^d$. Thus the expected number of allowed $d$-subsets is at most $\binom Ld p^d$.

In the separate singleton layer, the expected number of allowed $j$-subsets is $\binom vj(1-j/g)\le\binom vj p^j$ for $j\le v$ by Bernoulli’s inequality. The two allowed counts are independent. Multiplying their generating polynomials in $1+z$ and using Vandermonde’s identity proves (4) is nonnegative for their union. This is `qOne_localGap_nonneg`. In particular this branch requires no bounded-degree exception.

## 4. Dense doubled subsets ($q=0$, small $g$)

Assume $2\le g<40$ and $34(s-1)\ge31(n-1)$. We first handle the doubled layer alone. Define
$$
 D^*_d(u)=\binom{2u}{d}p^d-
 \left[(1-u/g)\binom{2u}d+(u/g)\binom{2u-2}d\right].
$$
Degrees zero and one give equality. Degrees above $2g$ vanish. For $2\le d\le2g$, put $c=\binom d2$, $\alpha=gp^d-g+d$. Two applications of Pascal’s identity give
$$
 gcD^*_d(u)=\binom{2u-2}{d-2}u\,[(2u-1)\alpha-c]. \tag{6}
$$
At $u=0$ both sides vanish. The elementary scalar estimate used here is
$$
 17c\ \le\ \alpha[17+31(g-1)]. \tag{7}
$$
It has just $\sum_{g=2}^{39}(2g-1)=1{,}520$ instances. Each follows by evaluating the two integers after multiplication by $2g^d$. The companion loops over exactly these pairs (`denseTable` in Lean).

Let $M_1=\mathbb EU$ and $M_2=\mathbb E[U(U-1)]$. Counting one or two distinct sampled labels gives $M_1=gs/n$ and $M_2=g(g-1)s(s-1)/(n(n-1))$. Thus $34 M_2\ge31(g-1)M_1$. By (7), $\alpha\ge0$ and
$$
 \mathbb E\bigl[U((2U-1)\alpha-c)\bigr]
 =(M_1+2M_2)\alpha-M_1c\ \ge0 .
$$
The bracket multiplying $U$ increases with $U$. The signed weights $\Pr(U=u)u[(2u-1)\alpha-c]$ therefore give nonnegative mass to every upper tail. Indeed, such a tail either contains only nonnegative terms or removes only nonpositive terms from a nonnegative total. Multiplication by the nonnegative increasing binomial factor in (6) preserves this property, by the level-set argument of Section 2. At $u=0$ one may extend the binomial factor by its value at $u=1$, since its multiplier is zero.

Reinsert the independent singleton layer. In each degree $i$ the doubled-layer averaged measure dominates its old measure on upper tails. The corresponding singleton comparison holds pointwise in each degree $j$ by Section 3. For any joint upper set, its sections in each coordinate are upper tails. Subtract the two product measures in two stages and integrate the tail comparisons against the nonnegative other factor. Sum over $i+j=d$ and use Vandermonde. This proves (5). The Lean lemmas are `doubleGap_factor`, `dense_double_upper`, `joint_of_double` and `dense_zero_certificate`.

## 5. Two threshold comparisons for larger groups ($q=0$)

For $q=0$, (4) need not hold pointwise. For example, $g=2,u=1,v=0,d=2$ gives $D_d=-1/4$. We retain the upper-set test. In this section $n\ge40$. Write $t=s/n$, $z_0=b/n$, so $2t+z_0=2-2/n$. These are the means of $U/g,V/g$.

Conditional on $u,v$, let $X$ be binomial with $L=2u+v$ trials of success probability $1/g$. Then $\mathbb E X=L/g=\mathbb E C$ and $\mathbb E\binom{L-X}{d}=\binom Ld p^d$ by counting marked $d$-subsets. For $d\ge2$ and $0\le c'\le L$,
$$
 \binom{L-c'}d
 =\sum_{k=1}^{L-1}\binom{L-k-1}{d-2}(k-c')_+ . \tag{8}
$$
This follows by summing Pascal’s identity twice, or by counting $d$-subsets by their second smallest element. For fixed $k$ take the coefficient to be zero when $L\le k$. It is nonnegative and increasing in $L$. For $k\ge3$, $C\le3$ and equal means imply
$\mathbb E(k-X)_+-\mathbb E(k-C)_+=\mathbb E(X-k)_+\ge0$.
Thus it suffices that the gaps for $k=1,2$ give nonnegative integrals against every nonnegative increasing function of $U,V$. The binomial weights in (8) can be absorbed into that function. These two gaps are
$$
 \Delta_1=p^{2u+v}-(1-u/g)(1-v/g),\qquad
 \Delta_2=J(2u+v)-(u/g)(v/g),\quad
 J(m)=\mathbb E(\operatorname{Bin}(m,1/g)-2)_+ .
 \tag{9}
$$
The second identity again uses equal means and $\Pr(C=3)=uv/g^2$.

### The first threshold

Throughout these two threshold comparisons, take the grid to be the product of the actual marginal supports. A tail, event, or section of probability zero contributes zero to its unnormalized inequality. For each marginal, weight its law by a nonnegative increasing function of positive integral and normalize to mass one. Let $T,Z$ be the resulting means of $U/g,V/g$. Then $T\ge t$ and $Z\ge z_0$. This is the covariance inequality for two increasing functions, which follows by averaging the nonnegative product $(f(i)-f(j))(i-j)$ over independent copies. Jensen’s inequality bounds the respective weighted means of $p^{2U}$ and $p^V$ below by $p^{2gT}$ and $p^{gZ}$. It is therefore enough to prove
$$
 (1-T)(1-Z)\ \le\ p^{gW},\qquad W=2T+Z,\quad 2-2/n\le W\le3 .\tag{10}
$$
For completeness, the two marginal tilts suffice for a joint upper event. Take the maximum, over all upper tails of $U$ having positive probability, of the ratio of its integrals of $1-U/g$ and $p^{2U}$. Define the corresponding maximum for $V$ with $1-V/g,p^V$. Equation (10) applied to the maximizing pair implies that the product of the maxima is at most one. The tail bounds extend to all nonnegative increasing functions by level sets. Apply the $U$ bound to each section of a joint test, then the $V$ bound to the integral of that test against the positive $U$ denominator measure. The latter integral is still increasing in $V$. Independence proves the $\Delta_1$ assertion.

By the arithmetic–geometric mean inequality, $(1-T)(1-Z)\le(3-W)^2/8$. The following elementary observation bounds this quadratic by the required exponential. If $a<0$, $c\le W\le3$, $c<3$, $1/(3-c)+a/2\ge0$ and $(3-c)^2/8\le e^{ac}$, then
$$
 \frac{3-W}{3-c}=1-\frac{W-c}{3-c}
 \ \le\ 1+\frac{a(W-c)}2\ \le\ e^{a(W-c)/2}.
$$
Squaring and multiplying by the anchor inequality gives $(3-W)^2/8\le e^{aW}$.

* For $g\ge40$, take $c=39/20$ and $a=40\log(39/40)$. We have $c\le2-2/n$, $a\ge-40/39$ by $\log x\le x-1$ applied at $40/39$, and $e^{ac}=(39/40)^{78}\ge441/3200=(3-c)^2/8$ by integer arithmetic. The sequence $(1-1/g)^g$ increases for $g\ge2$. Indeed the ratio of successive terms is $\frac g{g+1}(1+1/(g^2-1))^g\ge\frac g{g+1}(1+g/(g^2-1))\ge1$. Hence $e^{aW}\le p^{gW}$.
* For $g\ge15$, take $c=2-2/n$, $a=g\log p$, and assume
  $$
  (n+2)g^{2g}\ \le\ 8n(g-1)^{2g}. \tag{11}
  $$
  Applying $\log x\le x-1$ at $p$ and $1/p$ gives $-15/14\le a\le-1$. Since $3-c=1+2/n\le21/20$, the slope condition holds. For $P=p^{2g}$, (11) says $P\ge(1+2/n)/8$. Thus $e^{ac}=P e^{-2a/n}\ge P(1+2/n)\ge(3-c)^2/8$. This time $e^{aW}=p^{gW}$.

### The second threshold

Put $A=P(2+2/p)$ and $B=1-P(1+2/p)$, where again $P=p^{2g}$. Adding a Bernoulli trial shows $J(m+1)-J(m)=g^{-1}\Pr(\operatorname{Bin}(m,1/g)\ge2)$, an increasing sequence of slopes. From the probabilities of zero and one success we get $J(2g)=A$ and $J(2g+1)-J(2g)=B/g$. Summing slopes on either side of $2g$ proves the discrete tangent inequality
$$
 J(L)\ge A+B(L/g-2).
$$
In the two ranges just considered we have
$$
 A\ge13/25,\qquad 1/2\le B\le61/100. \tag{12}
$$
For $15\le g<40$ these are 25 direct rational comparisons. For $g\ge40$, monotonicity gives $P\ge(39/40)^{80}\ge13/100$. Also $p^g\le2/5$ since $(1+1/(g-1))^g\ge 1+g/(g-1)+\binom g2/(g-1)^2\ge5/2$. Together with $2\le2/p\le80/39$, these inequalities give (12).

Consider an upper event $E$ of positive probability and write $T'=U/g$, $Z'=V/g$. For every value of $V$ having positive conditional probability given $E$, we have $\mathbb E[T'\mid V,E]\ge t$ since each section is an upper tail and the inputs are independent. Also $\mathbb E[Z'\mid E]\ge z_0$, since $\Pr(E\mid V)$ increases with $V$. The tangent bound gives
$$
 \Delta_2\ge A-2B+(2B-Z')T'+BZ'.
$$
Since $2B-Z'\ge0$, its conditional mean on $E$ is at least
$A-2B+2Bt+(B-t)\mathbb E[Z'\mid E]$.

If $t\le B$, substitute $z_0=2-2t-2/n$ for the last mean as a lower bound. This gives $A-2B/n-tz_0$. Completing the square gives $tz_0\le(1-1/n)^2/2$. The result is at least
$$
 13/25-1/2-(2\cdot61/100-1)/40-1/(2\cdot40^2)>0 .
$$
If $t\ge B$, use instead $\mathbb E[Z'\mid E]\le1$. The result is at least $A-B+(2B-1)t\ge A-2B(1-B)\ge A-1/2>0$. This proves the other half of (9), hence (5).

In particular all $g\ge40$ are covered without a density assumption. For $n\ge229$ every $g\ge15$ also satisfies (11), since
$$
 (1-1/g)^{2g}\ge(14/15)^{30}\ge(1+2/229)/8\ge(1+2/n)/8 .
$$
The second inequality is a comparison of two fixed rational numbers. The corresponding results in Lean are `qZero_cert_of_curves`, `large_qZero_cert`, `moderate_qZero_nat` and `infinite_moderate_qZero`.

## 6. The remaining two-dimensional grids

We describe an integer test for (5). The same test handles all the remaining dimensions, including an unbounded family. For $u,v\in\{0,\ldots,g\}$ let $L=2u+v$, $c_0(h)=g-h$, $c_1(h)=h$. Then
$$
 K_d(u,v)=g^{d+2}D_d(u,v)
 =g^2(g-1)^d\binom Ld-
 g^d\sum_{i,j=0}^1 c_i(u)c_j(v)\binom{L-2i-j}{d}. \tag{13}
$$
Only $2\le d\le3g$ need be considered. This integer depends on $g,u,v,d$ alone.

Given row and column weights on a rectangle, multiply (13) by their product. To find the minimum weight of an upper set, read the rows in increasing $u$. In row $i$, such a set starts at a column $j_i$, with $j_i$ weakly decreasing as $i$ increases. For a row of width $w$, let $j_i=w$ denote its empty suffix, using indices starting at zero. If $S_i(j)$ is the row sum starting at $j$, the minimum through row $i$ with final cutoff $j$ is
$$
 H_i(j)= S_i(j)+\min_{k\ge j} H_{i-1}(k),\qquad H_0(j)=0
$$
when rows are numbered starting at one. This follows by adjoining the last suffix to each permissible predecessor. The minimum of the final row gives the minimum over *all* upper sets, including the empty set. A zero minimum certifies nonnegative mass for each of them.

We use reference weights to avoid repeating this test for each $n,s$. If $\mu_i,\nu_j$ are positive weights and the desired masses $w_i,v_j$ have nonnegative increasing ratios $w_i/\mu_i,v_j/\nu_j$, nonnegative upper sums for $\mu_i\nu_j K_d(i,j)$ imply the same for $w_iv_jK_d(i,j)$. Multiply each upper indicator by the two ratios and use its decomposition into upper indicators. Actual masses may vanish. Hypergeometric masses are proportional to
$$
 M_{n,h,g}(i)=\binom hi\binom{n-h}{g-i}.
$$
This also describes the distribution above by counting the same intersections with the roles of the two subset sizes exchanged.

### Thirteen reference pairs for all $n\ge229$

It remains in these dimensions to treat $2\le g\le14$, $n\le2s+1$ and $34(s-1)<31(n-1)$. The last two conditions give
$$
 s/n\ge114/229,\qquad b/n\ge650/3893 .
$$
For the second bound use $s/n<31/34+3/(34n)$ in $b/n=2-2s/n-2/n$ and $n\ge229$. In particular $s,b\ge g$, so the upper endpoint $g$ is reachable for both actual counts.

Here is an explicit construction of each reference pair. Set $N=229$. For either bound $\theta=K/m$ from the preceding display and $0\le i<g$, define successive reference masses by
$$
 \frac{w_{i+1}}{w_i}=\frac{g-i}{i+1}
 \min\left\{\frac{\theta}{1-\theta},
         \frac{N\theta-i}{N(1-\theta)-(g-i-1)}\right\}. \tag{14}
$$
All displayed denominators and numerators are positive in this range. Start with $w_0=1$ and clear denominators. To prove that the same reference works in every dimension, put $A=(i+1)w_{i+1}$, $B=(g-i)w_i$. The two bounds in (14) are exactly
$$
 Am\le(A+B)K,\qquad (AN+Bi)m\le(A+B)KN+A(g-i-1)m .
$$
Add $n-N$ times the first bound to the second and use $h/n\ge K/m$. This gives $A(n-h-g+i+1)\le B(h-i)$, the adjacent likelihood-ratio condition for $M_{n,h,g}(i)/w_i$ wherever the left mass is positive. If the left mass is zero the desired cross-product inequality is immediate. Since $h\ge g$, positive masses continue to the terminal index. This proves monotonicity on the whole grid.

For each of the 13 possible $g$ use (14) twice and check (13) on the full square in every degree by the recurrence above. The minimum is zero in each instance. As a sample, the two reference vectors for $g=2$, scaled to coprime integer entries, are $(13225,26220,12882)$ and $(3505683,1405300,137150)$. Equations (13)–(14) completely determine this finite part without a data file. The infinite-dimensional conclusion is `infinite_middle_certificate`, using `largeN_cert_2_10` and `infinite_11_14`.

### Integer rectangles for $5\le n\le228$

The exact residual triples $(n,g,s)$ are those satisfying
$$
 \begin{gathered}
 5\le n\le228,\quad 2\le g\le\min(39,n),\quad n<40\ \Longrightarrow\ g\le n-2,\\
 0\le s<n,\quad 0\le 2n-2-2s<n,\quad 34(s-1)<31(n-1),
 \end{gathered}
$$
with the $g\ge15,\ n\ge40$ triples satisfying (11) removed. There are $165{,}993$ triples. In principle, for each of them one can run the upper-set recurrence directly using its two hypergeometric marginals. The supplied reference rectangles shorten the calculation. Their complete numeric contents are the `rectangle` declarations, `recordsFor` and `packed02` through `packed39` in the formal source.

A record specifies a rectangle $[a,a+h-1]\times[c,c+w-1]$, two caps $C_U,C_V$, and either positive reference arrays or an instruction to test each cell separately. Verify the following.

1. On the full $0,\ldots,g$ grid, every point with $u>C_U$ or $v>C_V$ has $K_d(u,v)\ge0$ for all $2\le d\le3g$.
2. On the rectangle, either every entry of (13) is nonnegative or the upper-set recurrence gives minimum zero after multiplication by the two reference arrays. The latter arrays have positive entries.
3. For each assigned triple, each actual marginal starts at or above its lower rectangle edge. Its upper endpoint lies within the rectangle or its corresponding cap is below the first index above the rectangle. In the reference case, check on each adjacent pair in the rectangle that $M(i)w_{i+1}\le M(i+1)w_i$.

Thus the portion of an actual upper set inside the rectangle has nonnegative signed mass by the reference argument (extend the upper set from the actual support by upward closure if necessary). Every attainable point outside the rectangle passes the first test. This proves (5) on the entire support.

The assignment is stored as $5{,}618$ inclusive dimension intervals at fixed $(g,k)$ with $k=n-s$, hence $b=2k-2$. On a supported edge the successive mass ratios for $U,V$ are respectively
$$
 \frac{g-i}{i+1}\frac{n-k-i}{k-g+i+1},\qquad
 \frac{g-i}{i+1}\frac{b-i}{n-b-g+i+1}.
$$
The first increases with $n$ and the second decreases. Cross multiplication and checking the support endpoints therefore allow the formal proof to verify an entire interval using its lower endpoint for $U$ and its upper endpoint for $V$. The scalar companion instead enumerates the residual triples directly from the displayed inequalities and checks each individual likelihood ratio using exact binomial coefficients. It reads all $439$ active rectangles, of which $191$ pass the pointwise test and $248$ use upper sums.

The formal source speeds the degree comparisons by evaluating the two positive polynomials underlying (13) at radix $T=2^{24g+32}$. With product reference weight $w'$, these polynomials are
$$
 w'g^2(1+(g-1)X)^L,\qquad
 w'\sum_{i,j=0}^1c_i(u)c_j(v)(1+gX)^{L-2i-j}.
$$
Infeasible negative exponents carry zero weight. The $d$th digit recovers the required positive or negative part after checking its coefficient bound $w'g^2(g+1)^{3g}<T/2$. The proof checks digit bounds on intermediate sums and checks lower-bound inequalities for the proposed row minima. Subtracting a common positive offset then gives a valid signed lower bound for every upper set. The single-degree recurrence above avoids digit packing entirely. The formal connection from the finite data to (5) is given by `packed_results` and `finite_of_cores`.

## 7. Endpoints and completion

**Three original variables.** Write $x_1=a$, $x_2=a+b$, $x_3=a+b+c$. The integer numerator $648G_3$ is
$$
 8(x_1^3+x_2^3+x_3^3)^4-
 81\prod_{i=1}^3\left(x_i^4+\Bigl(\prod_{j\ne i}x_j\Bigr)^2\right).
$$
It is homogeneous of degree 12 and has 91 possible coefficients, of which 88 are strictly positive and three are zero. Here and in the four-variable check the numbers can be reproduced without a polynomial algebra system. For a monomial $x^\alpha$ and a gap exponent $m$ of the same total degree, its coefficient after cumulative substitution is
$$
 B(\alpha,m)=\prod_{j=1}^n
 \binom{\sum_{i\ge j}\alpha_i-\sum_{i>j}m_i}{m_j}. \tag{15}
$$
Assign the $m_n$ occurrences of the most restrictive gap first, then the $m_{n-1}$ occurrences of the next gap, and so on. For $n=3$ expand the first power by the multinomial theorem and the product by its eight subsets, and apply (15). The formal proof `three_numerator` instead expands the displayed integer expression directly and proves each term nonnegative.

**Four rounded variables.** Let $A=(a,b,c,d)$ be any chain, let $e_j$ denote the elementary symmetric polynomial, and let $A^2=(a^2,b^2,c^2,d^2)$. Formula (2) becomes $H(A)=F/96$, where
$$
 F=2abcd\,e_2(A)+6abcd\,e_1(A^2)
       +e_2(A^2)e_2(A)+6e_3(A^2).
$$
Substitute four successive gap sums for $A$. The integer polynomial $3(a+b+c+d)^6-128F$ is $12288(\bar A^6-H(A))$. All 84 coefficients of degree six in four gaps pass (15), with four zeros. In Lean, `fourNumerator_eq` gives a positive-term expansion and `four_endpoint` proves the full statement. Coefficientwise nonnegative substitution of $a,b-a,c-b,d-c$ covers arbitrary chain entries.

**The three-level endpoint in dimensions $5$ through $39$.** After the last required averaging step, the list has entries $(a,b,c,\ldots,c)$; set $a=y_0$, $b=y_0+y_1$, $c=y_0+y_1+y_2$. Every such polynomial chain is obtained by a nonnegative substitution. In the average only the memberships of the first two labels have to be specified. For each $s$, retain its $q,b_s$ from Section 1, now writing $b_s$ for the singleton count to avoid confusion with the second chain entry. Let $D$ be the least common multiple of the $\binom n{b_s}$ for $0\le s<n$. Define the $5\times5$ integer array $w_{ih}$ by the following rule. Initialize it to zero. For each $s$ and each $(\epsilon_1,\epsilon_2,\eta_1,\eta_2)\in\{0,1\}^4$, add
$$
 m_s\frac{D}{\binom n{b_s}}
 \binom{n-2}{s-\epsilon_1-\epsilon_2}
 \binom{n-2}{b_s-\eta_1-\eta_2}
$$
to the entry with $i=q+2\epsilon_1+\eta_1$, $h=q+2\epsilon_2+\eta_2$. The two binomials count the remaining subsets on the equal entries. Therefore
$$
 2^nD H(a,b,c,\ldots,c)=\sum_{i,h=0}^4 w_{ih}a^i b^h c^{r-i-h},
 \qquad \sum_{i,h}w_{ih}=2^nD .
$$
In particular, the mixture weights in this terminal step matter. Applying (15), the inequality for the coefficient of $y_0^\ell y_1^j y_2^k$, where $\ell=r-j-k$, is exactly
$$
 \begin{split}
 2^nD \binom rk\binom{r-k}j\, n^\ell(n-1)^j(n-2)^k
 \ \ge\
 n^r\sum_{i,h=0}^4 w_{ih}
       \binom{r-i-h}k\binom{r-i-k}j. \tag{16}
 \end{split}
$$
On the left we used $n\bar A=ny_0+(n-1)y_1+(n-2)y_2$. On the right the $k$ most restrictive slots must all come from copies of $c$, and the next $j$ may come from either $b$ or the remaining $c$. For each $n$, loop over $0\le k\le r$ and $0\le j\le r-k$. All $\sum_{n=5}^{39}\binom{2n}{2}=40{,}250$ integer inequalities hold, as checked directly by the companion.

For comparison, the implementation in `ThreeFalling.check_implies_original` uses the falling factorial $(t)_j=t(t-1)\cdots(t-j+1)$, with $(t)_0=1$ and a zero value for $0\le t<j$. Multiplying both sides of (16) by $(r)_8$ and dividing by the positive $\binom rk\binom{r-k}j n^\ell$ gives the equivalent test
$$
 2^n D(r)_8 (n-1)^j(n-2)^k\ \ge\
 n^{k+j}\sum_{i,h=0}^4 w_{ih}
       (\ell)_i(r-k-i)_h(r-i-h)_{8-i-h}. \tag{17}
$$
Use natural subtraction in the second falling factorial when its argument would be negative; its multiplier $(\ell)_i$ is then zero. The cancellation uses $(t)_i\binom{t-i}k=\binom tk(t-k)_i$, or direct factorial cancellation on the feasible indices. Since $r\ge8$, the scaling is positive. The formal source verifies both the array representation and all the normalized comparisons before applying `endpoint_of_checks`.

We can now assemble (3). Dimension four uses its full endpoint. In dimensions $5$ through $39$, Sections 3–6 cover every group with $2\le g\le n-2$, and (16) bounds the final mixture. In dimensions at least $40$, the same sections cover every group through $g=n$, where equality holds. Consequently (3) holds for all $n\ge4$. Equation (1) transfers it to $G_n$. The direct numerator covers $n=3$, proving the coefficient assertion in all dimensions. The final Lean declarations are `root_two_obligations` and `MO121687.Full.coefficient_inequality`, with the registered target guarded by `type_of% @OMA.S_mo_121687.main`.

**Corollary for the original question.** The registered Lean statement asserts coefficient nonnegativity. To deduce strict increase, consider the two highest powers of $y_n$. Only $x_n$ contains $y_n$. In the product defining $G_n$, the factor indexed by $n$ has $y_n$-degree at most $r$, and each of the other $n-1$ factors has degree at most two. The whole product therefore has $y_n$-degree at most $2r<nr-1$ for $n\ge3$. In the power of the mean, any term that uses even one $x_i^n$ with $i<n$ has $y_n$-degree at most $n(r-1)<nr-1$. It follows that both highest powers come solely from $n^{-r}x_n^{nr}$. Thus
$$
 [y_n^{nr}]G_n=n^{-r}>0,\qquad
 [y_i y_n^{nr-1}]G_n=nr\,n^{-r}>0\quad(1\le i<n).
$$
The first monomial gives a strictly positive term in $\partial G_n/\partial y_n$ on the positive orthant, and the second gives one in each $\partial G_n/\partial y_i$. Every other derivative term has a nonnegative coefficient by the theorem. Hence $G_n$ is strictly increasing in every coordinate.

## Replaying the arithmetic

The companion [verify.py](verify.py) uses the Python 3.9+ standard library and exact integers or rational numbers. Run it with the standalone formal source as its only argument, for example

```sh
python3 verify.py /path/to/proofs/mo-121687.lean
```

It reads the finite rectangle and schedule literals from that file, reconstructs all other numerical inputs from the equations above, and checks degrees separately using the scalar recurrence. It also checks the strict counts of zero coefficients in dimensions three and four. Successful output for the source reviewed here is

```text
n=3: 91 coefficients, 3 zero
n=4: 84 coefficients, 4 zero
n=5..39: 40250 three-level coefficients
1520 dense slope inequalities and all scalar anchors
13 universal reference pairs, g=2..14
439 rectangles (191 pointwise), 5618 intervals, 165993 parameter triples
```

The certified quantities used by the arithmetic are the signs of (13) on every required upper set and of (16) at every required monomial. The Python replay uses only the finite data from the formal file. Whole-source verification and repository acceptance are recorded separately from this arithmetic check.

**Source versions.** The arithmetic replay above used v3, the 514,291-byte standalone Lean source with SHA-256 `c609e2eddac28990619edb45cc2cba6c61668f19c201990f09c0d3cef89b7600`. Its official whole-file check did not complete successfully. In v4, 382 numeric certificate declarations change their keyword from `theorem` to `def`. Their proposition types, proof bodies and certificate data are identical in the two files. The 512,763-byte v4 source has SHA-256 `f49fe489b9d03635db75f8e98af5fe661223df603a1762b13f830b0b28a9b4be`. The unchanged official whole-file checker passed this exact v4 source locally on 3 December 2026 at 12:44:17.743782 UTC. The axiom audit of the guarded solution reported only `propext`, `Classical.choice` and `Quot.sound`. Canonical pull-request acceptance and merge remain pending as of this revision.
