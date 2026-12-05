# Unconditional upper bounds for empty diagonal intervals

Let $P_X$ be the product of the primes through $X$, and let $F_X=E_X(X)/P_X$ be the probability that a uniformly chosen start modulo $P_X$ gives a length-$X$ interval without a unit. A direct application of **Banks–Ford–Tao, Corollary 6.2**, gives, for every fixed $K>0$ and all sufficiently large integers $X$,

$$
 F_X\le \exp\!\left[-K\sqrt{X\,\log\log X/\log X}\right].
$$

Their published corollary controls survivors after sieving through a much larger cutoff. The deduction below specifies the choice of its auxiliary parameter and transfers that result to the exact diagonal. The second argument gives a weaker logarithmic factor using a single application of the exponential Markov inequality. Both estimates imply a decay exponent of at least $1/2$ in [the quantitative relation between gap growth and frequency](GROWTH-AND-DECAY.md). [Banks, Ford and Tao, *Large prime gaps and probabilistic models*, equations (1.12), (5.2) and Corollary 6.2](https://doi.org/10.1007/s00222-023-01199-0)

## Deduction from the published corollary

Put $y=X-1$. Translating $[1,X]$ to the integer interval $[0,y]$ preserves the joint law of the forbidden residue at every prime. The uniform primorial phase gives independent uniform residues by CRT, so the two probability spaces agree on primes through $X$. Extend this law by independent uniform residues at the primes above $X$. Write $S_w$ for the number of surviving sites of $[0,y]$ after sieving through $w$.

In Banks–Ford–Tao's notation, $w_1=\sqrt{y/\log y}$ and $W_y$ is the minimum of $S_{w_1}$ over assignments at the early primes. Set $D_y=\sqrt{W_y\log y}$. For any fixed $A>0$ choose the paper's auxiliary **real** parameter $x_0=\exp(A D_y)$. Its hypothesis (5.2) is satisfied identically with the fixed positive constants $\alpha=1/(2A^2)$ and $\beta=2/A^2$. Both $x_0$ and $y$ tend to infinity. The implied constants and eventual thresholds in the corollary may depend on $A$. [Parameter range, equations (5.2)–(5.3)](https://doi.org/10.1007/s00222-023-01199-0)

Conditional on any early assignment, their Corollary 6.2 states that, except with probability $O_A(x_0^{-100})$,

$$
 \left|S_{y^8}-\frac{S_{w_1}}{16}\right|
 \ll_A \frac{\log_4 x_0}{\log_3 x_0}\,S_{w_1}.
$$

Here $\log_j$ denotes the $j$-fold iterated natural logarithm. For fixed $A$, the coefficient on the right eventually falls below $1/32$. Also $S_{w_1}\ge W_y>0$ eventually by (1.12). Hence $S_{y^8}>0$ off the exceptional event. For sufficiently large $X$ one has $X\le y^8$. Emptiness at cutoff $X$ forces emptiness at cutoff $y^8$, because adding more primes only removes sites. Averaging the uniform conditional bound therefore gives

$$
 F_X \le O_A\!\left(\exp[-100 A D_y]\right).
$$

Finally (1.12) gives $W_y\ge (4+o(1))y\log\log y/(\log y)^2$. Taking $A$ to be a sufficiently large **fixed** constant for each requested $K$ and absorbing the multiplicative constant proves the displayed bound. This also gives $-\log F_X /D_y\to\infty$, with $-\log 0=+\infty$. No uniform estimate in a growing $A=A(X)$ is used. [Author PDF, Corollary 6.2](https://ford126.web.illinois.edu/wwwpapers/gaps-model.pdf#page=30)

The same monotonicity works at every cutoff $w\le(h-1)^8$ for length $h$. In particular, for $h\sim\alpha x\log x$ with fixed $\alpha>0$, one gets $E_x(h)/P_x\le\exp[-K\sqrt{x\log\log x}]$ for every fixed $K>0$ eventually. This falls short of the fixed linear exponent $Tx$ used in the short-window R5 condition.

## An independent one-stage estimate

Freeze any assignment through $z=\lfloor\sqrt{X/\log X}\rfloor$. Let $S$ be the surviving sites of $[1,X]$ and $m=|S|$. Applying (1.12) to $[0,X]$ and then deleting the endpoint $0$ gives $m\gg X\log\log X/(\log X)^2$ uniformly in the assignment.

For $z<p\le X$, each individual residue class modulo $p$ meets $S$ in at most $C(X/p)/\log(2X/p)$ sites. This is the progression upper-bound sieve used in Banks–Ford–Tao §2.3; bounded $X/p$ is covered by the elementary occupancy bound. Since $X/z\asymp\sqrt{X\log X}$, choose an integer $L\ll\sqrt{X/\log X}$ bounding every row. [Progression estimate in §2.3](https://ford126.web.illinois.edu/wwwpapers/gaps-model.pdf#page=10)

Let $H_p$ count the sites of $S$ hit by the random residue at $p$. These variables are conditionally independent with $0\le H_p\le L$ and $\mathbb E H_p=m/p$. A complete cover requires $\sum H_p\ge m$. Convexity on $[0,1]$ gives $\mathbb E e^{tH_p/L}\le 1+(e^t-1)m/(pL)$. The exponential Markov inequality consequently bounds the conditional cover probability by

$$
 \exp\!\left[-\frac mL
 \left(t-(e^t-1)\sum_{z<p\le X}\frac1p\right)\right].
$$

Mertens' theorem gives $\sum_{z<p\le X}1/p\to\log2<1$, so a sufficiently small fixed $t>0$ makes the bracket positive and bounded away from zero. After averaging, this proves $F_X\le\exp[-c\sqrt X\,\log\log X/(\log X)^{3/2}]$. With the elementary cap $L\le X/z+1$, the denominator is $(\log X)^{5/2}$. These elementary estimates explain the square-root power, whereas the published multistage analysis gives the larger exponent in the first display.


### Uniformity after more primes are fixed

The same one-stage argument permits additional prescribed residues. Fix $0<\alpha<1/2$, put $w=\sqrt{X/\log X}$, and freeze through $z=w(\log X)^\alpha$. Each prime in $(w,z]$ can remove at most $2X/[p\log(2X/p)]$ sites by the progression estimate. Partial summation and the prime number theorem give $\sum_{w<p\le z}1/p=(2\alpha+o(1))\log\log X/\log X$. Since $\log(2X/p)\sim(\log X)/2$ uniformly in this band, the total loss is at most $(8\alpha+o(1))X\log\log X/(\log X)^2$. Subtracting from the leading constant 4 in (1.12) leaves a positive constant $4-8\alpha$ in the lower bound on the survivor count.

The row cap after the larger cutoff is $O_\alpha(\sqrt X/(\log X)^{1/2+\alpha})$. The remaining reciprocal-prime sum still tends to $\log 2$. Uniformly over **every** choice of residues through $z$, the conditional probability of eventual complete coverage through $X$ is at most
$
 \exp\!\left(-c_\alpha\frac{\sqrt X\,\log\log X}{(\log X)^{3/2-\alpha}}\right).
$
The [finite rational-weight argument](DIAGONAL-CONCENTRATION.md) also gives this estimate with weight parameter $1/2$. Corollary 6.2 in the published paper conditions through the smaller cutoff $w$. [Banks, Ford and Tao, §2.3 and Corollary 6.2](https://doi.org/10.1007/s00222-023-01199-0)


### A stronger conditional estimate from the intermediate BFT lemmas

Set $y=X-1$, $w_1=(y/\log y)^{1/2}$, $z=w_1(\log y)^\alpha$ with fixed $0<\alpha<1/2$, and $D_y=(W_y\log y)^{1/2}$. For every fixed $K>0$, uniformly over every prescribed residue assignment through $z$, the conditional probability of complete coverage through $X$ is at most $\exp(-KD_y)$ for all sufficiently large $X$. The following argument combines BFT's Lemmas 5.1 and 5.2 with the finite row bound above.

1. **Cutoffs and deterministic survivors.** Fix $A>K$, take $x_0=\exp(AD_y)$ and $\ell=\log_3 x_0$. This satisfies (5.2) with fixed constants depending on $A$. Equation (1.12) gives $(2+o(1))w_1\sqrt{\log_2 y}\le D_y\le(1+o(1))\sqrt y$. BFT's cutoffs are $w_2=AD_y\ell$ and $w_3=AD_y(\log_2x_0)^2$. Here $\log_2x_0\sim(\log y)/2$ and $\ell=\log_2 y+O(1)$, so $w_3/z\to\infty$ and $w_3=o(y)$. Write $S_v$ for the surviving set at cutoff $v$, and $Q=|S_{w_1}|\ge W_y$. The row loss bound just proved gives $|S_z|\ge(1-2\alpha+o(1))Q$ for every prescribed assignment.
2. **Loss up to the comparison cutoff.** Lemma 5.1 gives $|S_{w_2}|\ge Q/2\ge W_y/2$ for every completion. Lemma 5.2 bounds the probability of losing at least $|S_{w_2}|/\ell$ between $w_2$ and $w_3$ by $O_A(x_0^{-100})$. For $z\le w_2$, average this bound over completions through $w_2$. For $w_2<z$, let $B=S_{w_2}$ and $T=S_z\subset B$ be the actual fixed sets. Couple the actual random residues for $z<p\le w_3$ with new independent comparison residues for $w_2<p\le z$. Each member of $T$ hit by the actual late rows is a member of $B$ hit by the comparison experiment because the two experiments use identical residues above $z$. Its loss is therefore bounded by the comparison loss, to which Lemma 5.2 applies. In both cases, outside an event of probability $O_A(x_0^{-100})$, one has $|S_{w_3}|\ge (1-2\alpha)Q/4$ for large $y$.
3. **Remaining independent rows.** For a good profile at $w_3$, the progression bound in §2.3 gives a common cap $L\ll y/(w_3\log y)$ for all remaining rows. Their reciprocal sum tends to $\log 2$. The fixed rational weight $\lambda=1/2$ therefore gives a conditional complete-coverage probability of at most $\exp[-c_\alpha W_y w_3\log y/y]$. By (1.12), this exponent in absolute value is at least a positive constant times $AD_y(\log y)\log_2 y$. Adding the exceptional probability $O_A(\exp(-100AD_y))$ gives the assertion for each fixed $K$.

The prescribed rows extend beyond the early cutoff in Corollary 6.2. The comparison uses Lemma 5.2 before imposing any of the additional prescribed rows in its own experiment. [BFT, Lemmas 5.1 and 5.2](https://ford126.web.illinois.edu/wwwpapers/gaps-model.pdf#page=25)

## A lower bound on the same probability

Write $\log_j$ for the $j$th iterated natural logarithm. There exists an absolute $C>0$ such that for all sufficiently large $X$
$$
 F_X\ge\exp\!\left[-C\frac{X\log_2 X}{\log X\,\log_3 X}\right].
$$
Indeed, equation (1.1) of Ford, Green, Konyagin, Maynard and Tao gives $Y(w)\ge c w\log w\,\log_3 w/\log_2 w$ for some absolute $c>0$. Take $w$ to be the ceiling of $A X\log_2 X/(\log X\,\log_3 X)$ with $A>2/c$. Then $w<X$ eventually, $\log w\sim\log X$, and both subsequent iterated logarithms are asymptotic to those at $X$. Hence $Y(w)\ge X$. The $P_X/P_w$ lifts of one covering phase at cutoff $w$ are distinct covering phases at cutoff $X$. Therefore $F_X\ge 1/P_w$, and $\log P_w\ll w$ proves the bound. [Ford, Green, Konyagin, Maynard and Tao, *Long gaps between primes*, equation (1.1)](https://www.ford126.web.illinois.edu/wwwpapers/primegaps2.pdf#page=3)

In particular $-\log F_X=o(X)$ unconditionally, so for every fixed $c>0$ one has $F_X>e^{-cX}$ for all sufficiently large $X$. The diagonal reformulation retains a positive exponent loss $\eta$ even when the original conjecture is assumed.
