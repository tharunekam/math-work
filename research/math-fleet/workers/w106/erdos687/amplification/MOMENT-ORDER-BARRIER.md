# A lower bound on the number of moments needed for the R5 estimate

Write $P_y=\prod_{p\le y}p$. Choose a start uniformly modulo $P_X$, let $K$ count the integers coprime to $P_X$ in its length-$X$ window, and let $A_j$ be the number of starts with $K=j$. The R5 reduction needs $P_x A_0<P_X$ eventually for every fixed integer parameter $s\ge2$, with
$$
 X=x\,2^{\lfloor\log_2(x)/s\rfloor}.
$$
All logarithms without a subscript below are natural.

**Theorem.** Fix $s\ge2$ and $0<\eta<2s$. For every sufficiently large integer $x$, put $d=\lfloor(2s-\eta)x/\log x\rfloor$. There exists a nonnegative integer histogram $(B_j)$ with the same period $P_X$ and the same moments as the true window through degree $d$, for which $B_0\ge P_X/P_x$. It has the same attained maximum as the true window. The counts can also retain their original parity component by component. In particular
$$
 \sum_j \binom j\ell B_j=\sum_j\binom j\ell A_j
 \qquad(0\le\ell\le d).
$$

Let $d_{\min}(x,s)$ be the least degree at which the period, the attained maximum and the initial binomial moments force the strict R5 test among nonnegative integer histograms. Set $d_{\min}(x,s)=+\infty$ if no degree does so. The theorem and the prime number theorem give
$
 \liminf_{x\to\infty}\frac{d_{\min}(x,s)}{\pi(x)}\ \ge\ 2s .
$
Here $\pi(x)$ counts primes up to $x$. For $s=2$ the lower limit is at least four. The same obstruction applies if the maximum is only supplied as a ceiling, or if the parities of all individual bins are also supplied. A sieve proof can also use the positions of survivors, their simultaneous congruences, or other arithmetic information. The strict inequality for the actual primorial windows remains open.

The [finite moment census](../frequencies/occupancy/through101/MOMENT-DEPTH.md) solves the corresponding sufficiency question exactly for the passing tests through $X=101$. The theorem here is asymptotic and uses no entries from that census.

## Integer interpolation moves mass to zero

Suppose a period of $P_X$ phases has counts $A_j$. Take $d+1$ positive lattice sites $n_i=r(b+i)$, with positive integers $r,b$ and $0\le i\le d$. Interpolation at zero gives, for every polynomial $f$ of degree at most $d$,
$$
 f(0)=\sum_{i=0}^d c_i f(n_i),\qquad
 c_i=(-1)^i\binom{b+i-1}{i}\binom{b+d}{d-i}.
$$
Indeed the coefficient is $\prod_{j\ne i}(-(b+j))/(i-j)$, and the spacing $r$ cancels. In particular, the coefficients are integers. If $L=\max_i|c_i|$ and each selected bin contains at least $TL$ phases, add $T$ at zero and subtract $Tc_i$ at $n_i$. All counts stay nonnegative. The identity for $f=1$ preserves their total and the identities for $f(j)=\binom j\ell$ preserve all the specified binomial moments.

Take $T=P_X/P_x$, an integer since $x\le X$. The modified count at zero reaches the failure threshold. Strict slack in the lower bounds keeps all previously positive selected bins positive and therefore preserves the attained maximum. If the selected bins have probabilities at least $w$, the sufficient condition for strict slack is $P_x>L/w$.

## A directly checkable finite obstruction

Let $X\ge11$ and reserve $d\ge1$ distinct primes $3X/4<q\le X$. Write $N$ for the remaining primorial, and $\mu=X\varphi(N)/N$ for the mean old count. Assume $4d\le\mu$. Some old count $k\ge\mu/2$ has probability at least $\mu/(2X^2)$. The counts above that threshold have total probability at least $\mu/(2X)$ by the mean bound, and there are at most $X$ positive count values.

The old modulus is even, so all surviving sites have the same parity. Distinct such sites differ by less than $X$ and cannot be congruent modulo a reserved odd prime, since their difference would have magnitude at least $2q$. For a current count $j$, a uniform choice at $q$ deletes one survivor with probability $j/q$ and preserves the count with probability $1-j/q$. The Chinese remainder theorem makes each newly chosen residue independent of the earlier residues. The count changes according to those conditional probabilities.

Start with the bin $k$. During the $d$ steps the count is at least $k-d\ge k/2$. Also $k\le\lceil X/2\rceil\le6X/11$. Thus both the probability of deleting and the probability of keeping the count at each step are at least $k/(2X)$. For each $0\le i\le d$ prescribe a sequence with exactly $i$ deletions. This proves that all bins $k-d,\ldots,k$ have final probability at least
$$
 w_k=\frac{\mu}{2X^2}\left(\frac{k}{2X}\right)^d .
$$
The interpolation coefficients on these consecutive sites have magnitudes at most $k^d/(\lfloor d/2\rfloor!\lceil d/2\rceil!)$. The $k^d$ cancels. Consequently
$$
 P_x\,\mu\,\lfloor d/2\rfloor!\,\lceil d/2\rceil! >
 2X^2(2X)^d
$$
suffices to construct a competing histogram preserving the period, the attained maximum and the first $d$ moments.

The [finite checker](check_r5_order.py) substitutes the smaller integer $\lfloor X\varphi(P_X)/P_X\rfloor$ for $\mu$ and verifies the strict inequality by integer arithmetic. These four examples give degrees that can be matched, so even all moments through the displayed degree cannot force the strict test.

| $x$ | $s$ | $X$ | Full-sieve mean rounded down | Number of primes in $(3X/4,X]$ | Matched degree |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1,024 | 2 | 32,768 | 1,768 | 787 | 122 |
| 4,096 | 2 | 262,144 | 11,795 | 5,296 | 460 |
| 1,024 | 3 | 8,192 | 509 | 227 | 127 |
| 4,096 | 3 | 65,536 | 3,316 | 1,491 | 562 |

## Many late primes spread the conditional count

For the asymptotic result, reserve all $M$ primes in $(3X/4,X]$. Put $\tau=\sum_q 1/q$. Use the same old count $k$ with mass at least $\mu/(2X^2)$. Let $S$ be the final count conditional on this old bin. Its law depends only on $k$ because each deletion probability depends only on the current count. Assume $\tau\le1/4$.

This conditional law is Poisson binomial, meaning it is the law of a sum of $k$ independent Bernoulli variables with potentially different parameters. To prove this, start with the probability generating polynomial $G(z)=z^k$. Applying one prime sends it to
$$
 G(z)+\frac{1-z}{q}G'(z).
$$
Suppose $G$ has real nonpositive roots $\rho$. The quotient of $qG+(1-z)G'$ by $G$ equals
$$
 q-k+\sum_{\rho}\frac{1-\rho}{z-\rho},
$$
with multiplicities. Here $q>k$. The quotient decreases strictly between successive distinct poles, with one zero to the left of the leftmost pole and one in each gap. A pole of multiplicity $m$ in $G$ leaves a root of multiplicity $m-1$ in the new polynomial. This accounts for all $k$ roots, all nonpositive. Induction and normalization at $z=1$ give a product of Bernoulli generating factors. This distributional representation permits exponential tilting of the final count. In the original sieve the conditional deletion probabilities change with the number of survivors. [Background on Poisson binomial laws](https://arxiv.org/abs/1908.10024)

Write $m=\mathbb E S$ and $V=\operatorname{Var}S$. At an intermediate stage with random count $Z$, a new prime gives
$$
 \mathbb E Z'=(1-1/q)\mathbb E Z,\qquad
 \operatorname{Var}Z'=(1-1/q)^2\operatorname{Var}Z+
 \mathbb E[(Z/q)(1-Z/q)] .
$$
Every product of retained mean factors is at least $1-\tau\ge3/4$. Consequently $m\ge3k/4$. At each step $Z\le k\le3X/5$, so $1-Z/q\ge1/5$. Each variance contribution before subsequent factors is at least $3k/(20X)$, and the subsequent squared factors retain at least $9/16$ of it. Summing the lower and upper bounds gives
$$
 \frac{kM}{16X}\le V\le k\tau\le k/4 .
$$

## Integer bins near the conditional mean

For $d\ge2$ and $V\ge100d$, take $r=\lfloor\sqrt{V/d}\rfloor$, $b=\lfloor m/r-d/2\rfloor$ and $n_i=r(b+i)$ for $0\le i\le d$. These are positive integers with $|n_i-m|\le\sqrt{Vd}\le V/10$. They lie within $[1,k]$ since $m\ge3k/4$ and the Bernoulli representation gives $V\le k-m$.

For each such integer $n$, tilt the conditional law by a factor $e^{tS}$ and normalize it. With $\psi(t)=\log\mathbb E e^{tS}$, the tilted mean is $\psi'(t)$ and the tilted variance is $\psi''(t)$. Each Bernoulli parameter $p$ contributes tilted variance $p(1-p)e^t/(1-p+pe^t)^2$, between $e^{-|t|}$ and $e^{|t|}$ times its original variance. As $\psi''(t)\ge V/e$ for $|t|\le1$, there is a tilt with mean exactly $n$ and $|t|\le e|n-m|/V$. Convexity gives $\psi(t)-tn\ge-e(n-m)^2/V\ge-ed$.

The tilted Bernoulli sum is unimodal. For completeness, convolution by a Bernoulli law preserves log-concavity on interval support. For probabilities $a_j$ before convolution, expanding the new log-concavity inequality gives nonnegative multiples of the consecutive log-concavity inequalities and $a_ja_{j-1}-a_{j-2}a_{j+1}\ge0$, the latter by the ordered consecutive ratios. This proves the assertion by induction, including deterministic factors by translation.

An integer-valued law on $[0,k]$ with integer mean $n$ puts probability at least $1/(k+1)$ on each inclusive side of $n$. Indeed $\Pr(S\le n)\ge1/(n+1)$ by bounding the complementary event using the mean, and reflection gives the other bound. Each side therefore contains an atom of mass at least $(k+1)^{-2}$. By unimodality the mass at $n$ is at least this large. Undoing the tilt proves that the original conditional mass at each selected $n_i$ is at least $e^{-ed}/(k+1)^2$. Its unconditional mass is at least
$$
 w=\frac{\mu\,e^{-ed}}{2X^2(k+1)^2}.
$$

On this dilated lattice the integer interpolation weights satisfy
$$
 L\le\left(\frac{2e k}{d r}\right)^d
 \le\left(\frac{4e k}{\sqrt{dV}}\right)^d
 \le\left(16e\sqrt{\frac{kX}{Md}}\right)^d.
$$
The first inequality uses $\binom di\le2^d$ and $d!\ge(d/e)^d$ in the coefficient formula. The second uses $r\ge\frac12\sqrt{V/d}$. It follows that the sufficient cost $L/w$ is at most
$$
 \frac{2X^2(k+1)^2}{\mu}
 \left(16e^{1+e}\sqrt{\frac{kX}{Md}}\right)^d .
$$

## Passing to the R5 scale

The prime number theorem gives $\log P_x\sim x$, $M\sim X/(4\log X)$ and $\tau=O(1/\log X)$. Mertens' product theorem gives $\mu\ge X\varphi(P_X)/P_X\gg X/\log X$. These estimates imply $V\gg X/(\log X)^2$ for the chosen bin. [Prime number theorem in the $\vartheta$ and $\pi$ forms](https://www.math.lmu.de/~forster/v/ann/annth_11.pdf) · [Mertens' product theorem](https://zteitler.github.io/analytic-number-theory-notes/sec-mertens.html)

The floor in the definition of $X$ gives $\tfrac12x^{1+1/s}<X\le x^{1+1/s}$. With $d=\lfloor(2s-\eta)x/\log x\rfloor$, we have $d=o(V)$ and $\log(X\log X/d)=(\log x)/s+O_{s,\eta}(\log\log x)$. Using $k\le X$ in the cost bound yields
$$
 \log(L/w)\le \frac d2\log(X\log X/d)+O(d+\log X)
 \le \left(1-\frac{\eta}{2s}+o(1)\right)x .
$$
Hence $P_x>2L/w$ eventually. Adding $2T$ at zero gives the asserted competitor with strict count slack and preserves all bin parities. More generally one can add $u_xT$ for any positive integer sequence with $\log u_x=o(x)$, preserving each original bin count modulo $u_x$. This concludes the proof.

For the eventual even lengths $X$, reflection of a start $a$ to $-a-(X-1)$ (using offsets $0,\ldots,X-1$) has no fixed start modulo the even primorial. Both starts have the same occupancy, so the parity preserved by this construction is a genuine property of the original counts.

### A smaller second-order term

One can refine the cost to $\tfrac d2\log(X/d)+O(d+\log X)$ by choosing a more typical old count. Put $\rho=\varphi(N)/N$. At distance $t>0$ the probability that both sites survive is at most $\rho^2 t/\varphi(t)$. At prime divisors of $N$ that divide $t$, the ratio to the product of the single-site probabilities is $1/(1-1/p)$. At other primes it is at most one. The elementary divisor expansion gives
$
 \sum_{t\le X}\frac{t}{\varphi(t)}
 \le X\prod_p\left(1+\frac1{p(p-1)}\right)\le eX .
$
The last inequality uses $\sum_{n\ge2}1/[n(n-1)]=1$. Thus the old count $Y$ has $\mathbb E Y^2\le\mu+2e\mu^2$. By Cauchy–Schwarz, $\Pr(Y\ge\mu/2)\ge\mu^2/(4\mathbb E Y^2)$. Markov's inequality bounds $\Pr(Y>64\mu)$ by $1/64$. For $\mu\ge1$ the difference is a positive absolute constant. Some integer $k$ between $\mu/2$ and $64\mu$ therefore has old-bin mass $\gg1/\mu$. Use this bin in the same proof. Because $\tau\le1/4$, the old and full-sieve means differ by a bounded factor, giving $\mu\asymp X/\log X$. It follows that $kX/(Md)\ll X/d$, which gives the stated refinement.

## Reproducing the finite checks

Run both commands from this directory with Python 3.9 or later.

```sh
python3 -I check_r5_order.py
python3 -I check_moment_blocks.py
```

The [finite-order checker](check_r5_order.py) verifies the four displayed degree bounds using exact integers. The [moment-block checker](check_moment_blocks.py) tests the integer interpolation identities on 6,000 lattices and compares 24,640 conditional deletion-pattern counts with direct enumeration of 3,652,092 CRT starts. In one example of period 870,870, the true count of empty starts is zero. Moving mass by the interpolation identity gives a histogram with 29 empty starts at the threshold 29 and the same first moment. The checker also uses exact polynomial arithmetic to verify the root counts in 66 conditional polynomials and 648 additional transformations. For three larger conditional laws it checks 246 individual bin-probability bounds. These finite checks accompany the asymptotic proof above.
