# Matching witnesses with a growing congruence modulus

Put $m=\log X$. Say that the class $r\bmod q$ is supported when there
are ordinary and squared Fibonacci indices $s_0,t_0>1$, at least one
of $F_{s_0},F_{t_0}$ odd, such that the prime residual
$r-F_{s_0}-F_{t_0}^2$ is coprime to $q$. For odd $q$, choose a lift of
$r$ to modulo $2q$ that makes this residual odd. For even $q$, its
coprimality already makes it odd. Write $M=\operatorname{lcm}(2,q)$.

Fix $\epsilon>0$ and two separated, positive power bands for the
ordinary term $F_s$ and the squared term $F_t^2$ with upper exponents
strictly below one. Choose the bands so that the corresponding integer
index ranges are disjoint and the larger term changes by more than
the entire span of the smaller term. Either orientation is possible
by assigning the bands with strict margins. Uniformly for
$X^{0.525}\le H\le X$, $q\le m^{1/2-\epsilon}$ and every supported
$r\bmod q$, at least $cH/q^2$ integers $n\in(X,X+H]$ in this class
have a matching of at least $c' m/q^2$ representations
$n=p+F_s+F_t^2$. Their primes are odd, their shifts distinct, and the
matched witnesses all have distinct ordinary indices and distinct
squared indices. Constants can depend on the bands and $\epsilon$.

More precisely, with $L=12\pi_F(M)$ and $\pi_F$ the Fibonacci-pair
period, the count is $\gg H/(qL)$ and the matching size is
$\gg m/L^2$. The classical period bound $\pi_F(M)\le6M$ gives the
stated powers of $q$. The elementary orbit bound $\pi_F(M)\le M^2$
alone gives $\gg H/q^3$ inputs and $\gg m/q^4$ matched witnesses.

## Uniform first moment

Restrict both index sets to the classes of the chosen support seed
modulo $L$. Their Fibonacci residues and parity agree with the seed.
Each band contains $\asymp m/L$ indices: the constants in the
exponential growth of $F_n$ are absolute and $L=o(m)$. All shifts
$d=F_s+F_t^2$ are $o(X)$, uniformly over the bands.

The uniform estimate $\gg H/(\varphi(M)m)$ for primes in the fixed
residual class in $(X-d,X+H-d]$ follows from Alweiss–Luo, Theorem 2.3.
Use their parameters $y=X+H-d$, $x=y+1$, $z=\max(H,x^{0.525})$ and
$Q=M$. Their sum of maximum absolute errors over all moduli up to $Q$
bounds its individual $M$-term by $O_A(H/m^A)$. This is $o(H/(\varphi(M)m))$
uniformly in our range, say with $A=4$. Their level condition holds
since $M$ is polylogarithmic. This applies directly to each edge's own
translated interval, even for shifts much larger than $H$.

For the graph $G_n$ of allowed witnesses with $n\equiv r\pmod M$,
summing its edge count $E_n$ gives
$$\sum_n E_n\gg {Hm\over L^2\varphi(M)}.$$

## Upper bounds on the progression

The ordinary upper-bound sieve, applied to two distinct linear forms
in the variable $k$ with $n=r+Mk$, bounds pairs of primes of fixed
nonzero difference $h$ here by
$$
\ll {H\over M m^2}
       \left({M\over\varphi(M)}\right)^2 W(h),
\qquad W(h)=\prod_{\ell\mid h}(1+1/\ell)
$$
with prime factors $\ell$. For a single form the upper bound is
$\ll H/(\varphi(M)m)$. To see uniformity in all translations, the
interval of $k$ has length $N\asymp H/M$ and $\log N\asymp m$. A
prime $\ell\mid M$ rules out zero classes, since the constant residual
is a unit. For $\ell\nmid M$ there are two excluded classes unless
$\ell\mid h$, when there is one. The sieve product divided by
$\prod_{\ell\le z}(1-1/\ell)^2$ is bounded by
$(M/\varphi(M))^2\zeta(2)W(h)$. An inadmissible prime leaves no such
large prime pairs. For squarefree $d$ the interval count in the
excluded classes has error at most $2^{\omega(d)}$ uniformly. The
fundamental lemma's upper bound, with level $N^{1/2}$ and sifting
bound $N^{1/C}$ for a sufficiently large absolute $C$, absorbs the
total remainder $O(N^{1/2}(\log N)^{O(1)})$. The dimension bound is
uniform because at most two classes are excluded at every prime.
All primes counted here are $\asymp X$.

## Second moment of the Fibonacci weights

The rank-of-apparition argument gives $\sum_{j\le J} W(F_j)^2\ll J$
for $j\ge1$. Indeed, expand the weight squared into squarefree
divisors with local coefficients $2/\ell+1/\ell^2$. Write $z(d)$
for the Fibonacci rank. For rank at most $R$ every such divisor
divides $P_R=\prod_{j\le R}F_j$. Its aggregate coefficient is at
most $W(P_R)^2\ll(\log(2R))^2$: split primes at $R^2$, use the
Mertens product below the cutoff and $\log P_R=O(R^2)$ above it.
Summing rank blocks shows that the sum of the divisor coefficients
weighted by $1/z(d)$ converges. Counting multiples of $z(d)$ among
$j\le J$ proves the claim with an absolute constant.

For ordinary index differences $s-v$ inside one class modulo $L$,
the weight $W(F_s-F_v)$ is bounded by $W(F_{(s-v)/2})W(F_{s+v})$.
For squared indices one has
$F_t^2-F_u^2=F_{t+u}F_{t-u}$ when $t>u$ in the chosen class.
Both maps to the pair of positive index coordinates are injective.
The images are inside $[1,Cm]^2$ and each has $O((m/L)^2)$ points.
By Cauchy–Schwarz and the preceding second-moment estimate, the sum
of pair weights over either of those images is
$$
O\left({m\over L}
  \left[\sum_{1\le i,j\le Cm}W(F_i)^2 W(F_j)^2\right]^{1/2}\right)
=O(m^2/L).
$$

## Matching count

At any vertex the diagonal part of the degree-square sum over $n$ is
$O(H/(L\varphi(M)))$. Applying the two-prime sieve and the pair-weight
estimate to unequal neighbors bounds its off-diagonal part by
$O(HM/(L\varphi(M)^2))$. There are $O(m/L)$ vertices. Therefore
$$B=\sum_n\sum_{v\in G_n}\deg_n(v)^2
       \ll {HmM\over L^2\varphi(M)^2}.$$
For maximal matching sizes $\nu_n$ the matched endpoints meet all
edges, so Cauchy–Schwarz yields
$$\sum_n\nu_n\ge{(\sum_n E_n)^2\over 2B}
       \gg {Hm\over M L^2}.$$
There are at most $2H/M$ candidate inputs and each $\nu_n=O(m/L)$.
Choosing a sufficiently small constant threshold times $m/L^2$
leaves at least half of the last lower bound in the high-matching
set. Hence that set has size $\gg H/(ML)$, as claimed. Since $M$
lies between $q$ and $2q$, this is also $\gg H/(qL)$.

## Optimal-order matchings with a bounded number of prime divisors

For every fixed $k,A>0$ there are $c,\delta>0$ such that, uniformly for
$q\le m^A$ with at most $k$ distinct prime divisors, every supported
$r\bmod q$ contains at least $\delta H/q$ inputs with at least $cm$
matched witnesses. The constants may depend on $k,A$ and the two
bands. This includes every power of a prime, even when the prime
varies with $X$, and all moduli composed of the factors 2 and 5.
Only the *existence of a reduced residual* must be preserved from pair
to pair. Its precise residue modulo $q$ may vary among all the edges.

Here is the finite-period counting argument for this assertion. For
a prime $\ell$, write $P_\ell$ for its Fibonacci-pair period. A given
value $c\bmod\ell$ occurs at most four times in a full index period.
For each parity of $s$, Cassini's identity forces $v=F_{s+1}$ to solve
$v^2-cv-c^2=(-1)^s\bmod\ell$. The polynomial has at most two roots
in the prime field, and each of the resulting consecutive pairs
occurs once per period. Along a class of indices modulo $L$, a
specified forbidden Fibonacci value therefore occurs at most
$4(N\gcd(L,P_\ell)/P_\ell+1)$ times in $N$ consecutive indices
of that class.

Let $K=k+1$ account for adjoining 2 to the modulus. Start with $L=12$.
If some as yet untreated $\ell\mid M$ has $P_\ell\le16KL$, mark it
treated and replace $L$ by $\operatorname{lcm}(L,P_\ell)$.
At most $K$ iterations occur; each increases $L$ to at most $16KL^2$.
Thus the final $L$ is bounded in terms of $k$ alone. Take the index
classes of an original support witness modulo this $L$. For treated
primes the reduced-residual condition is automatic for every pair in
the rectangle. For each fixed squared index and each remaining prime,
there is a single forbidden value of the ordinary Fibonacci number.
The final inequality $P_\ell>16KL$ bounds its frequency by
$N/(4K)+4$. The union over even all $K$ primes excludes at most
$N/4+4K\le N/2$ once $X$ is large uniformly. Both index bands contain
$\gg_k m$ indices in their selected class. Consequently $\gg_k m^2$
pairs have a residual coprime to the full modulus. Powers of a prime
introduce no extra local losses.

For any separated rectangular family with at least $\alpha m^2$
admissible pairs, uniform reduced-class prime supply gives
$\sum_n E_n\gg\alpha Hm/\varphi(M)$. The unrestricted Fibonacci
pair-weight estimate bounds the total weight for one vertex by
$O(m^2)$, and the progression sieve above gives
$B\ll HmM/\varphi(M)^2$. It follows that
$\sum_n\nu_n\gg\alpha^2 Hm/M$. There are $O(H/M)$ candidate inputs
and each matching has $O(m)$ edges. Positive $\alpha$ in the supported
class therefore gives both claimed uniform lower bounds. If the
ordinary indices range over several classes modulo 12, split each
degree before squaring and apply Cauchy–Schwarz with factor 12.
The argument for the bounded-prime-factor family has already selected
one class on each side.

In particular, for every fixed $A$, all binary–quinary moduli
$2^a5^b\le(\log X)^A$ and **every** terminal-digit class have this
positive relative density of optimal-order matchings. Every class is
supported because modulo $\operatorname{rad}(2^a5^b)$ it suffices
to arrange a single ordinary Fibonacci value avoiding the residual
primes and of the needed parity. For instance take $t=2$, so $F_t=1$,
or $t=3$, so $F_t=2$, choosing $F_t$ of the input parity after a parity
lift. The targets $r-F_t^2-a$ for odd unit $a$ are odd, and all odd
values already occur modulo 10. The necessary Fibonacci
periodicity then preserves coprimality with every power.

## Every supported polylogarithmic modulus

The [translated rectangle theorem](../index-obstructions/translated-gaps/UniformRectangle.md)
gives an explicit dependence on the number $k$ of **odd** prime factors.
Suppose the prescribed input parity has any admissible pair escaping
the classes $r\bmod\ell$ for all odd $\ell\mid q$. Every pair of index
intervals of length
$B_k=6\cdot 3^k$
then contains such an escape of the same input parity. This follows
from the two ordinary and sign-quotient Cassini fibers per prime,
the $3^k$-term exponential-polynomial bound in one index coordinate,
and successive application in both coordinates. The source is pinned
at commit `0b43ed07093f177549290b7379622b8c8ac66480`, proof blob
`26002855cebb9054a8a3d743fcde98b8b248171e`.

For the chosen input parity put $M=\operatorname{lcm}(2,q)$ and take
the compatible class modulo $M$. For odd $q$ the two input parities
are considered as two separate lifts. For even $q$ the class already
determines its parity. In the separated positive power bands there
are at least $c_0 m$ consecutive possible indices on each side.
Partition each band into disjoint $B_k$-term intervals. As soon as
$B_k\le c_0m/2$, the two-dimensional grid contains at least
$c_1m^2/B_k^2$ pairs that satisfy the Sun parity condition and have
reduced residual modulo $M$. Each pair has its own prime residue,
and the lower bound in that residue is uniform. Consequently
$
\sum_n E_n\gg {Hm\over\varphi(M) B_k^2},\qquad
\sum_n\sum_v\deg_n(v)^2\ll {HmM\over\varphi(M)^2}.
$
For the second inequality enlarge to all admissible edges of the
two bands, grouping neighbors by index modulo 12 on each side before
squaring. Fixed $F_s$ and squared $F_t$ values now satisfy the
factorizations above within every group. A group of mutually
admissible prime pairs has reduced residuals on both forms, and any
nonzero odd difference cannot occur between two large odd primes.
The unrestricted mean of $W$ gives the upper estimate independently
of $k,q$ and of all escape choices.

The two factors of $\varphi(M)$ cancel after Cauchy–Schwarz, giving
$\sum_n\nu_n\gg Hm/(M B_k^4)$. At most $2H/M$ integers can contribute,
and every $\nu_n\le C m$. Choosing the qualifying threshold below
half the resulting mean gives
$
\#\{n:\nu_n\ge c m/B_k^4\}\ \gg\ {H\over M B_k^4}.
$
All implied constants are independent of the primes and the target
residue, for fixed bands and a fixed polylogarithmic exponent $A$.

For any fixed $A$ and **every** $q\le m^A$ we have
$(k+1)!\le q$ when $k\ge1$, since the product of $k$ distinct primes
is at least $2\cdot3\cdots(k+1)$. It follows from the last half of
the factorial that $k=O_A(\log m/\log\log m)$. In particular
$B_k^4=m^{O_A(1/\log\log m)}$, which also guarantees the box-size
condition for large $X$. Uniformly for every supported residue and
parity of every such modulus, one obtains
$
\gg {H\over q (\log X)^{o(1)}}\ \text{inputs with}\
  (\log X)^{1-o(1)}\ \text{pairwise matched prime witnesses each}.
$
Here each $o(1)$ may be bounded in absolute value by
$C_A/\log\log\log X$ for sufficiently large $X$.
The quantitative $B_k$ form is preferable at fixed $k$.

Finally, when $q$ has at most 35 distinct odd prime factors, the
[384-case certificate](../weighted-cover/structural35/all384-result.json)
excludes an entire cover in both input parities for **every** assignment
of forbidden residues to those primes. Taking those forbidden residues
to be $r\bmod\ell$ supplies the initial escaping pair automatically.
Since $B_{35}$ is an absolute constant, every such modulus
$q\le(\log X)^A$ and every compatible pair of class and parity has
$\gg H/q$ inputs, each with $\gg\log X$ matched primes. The computational
input is the exact 192 even and 192 odd branches, all infeasible,
committed at `dfe281c4333859ddb4b6d28e053fa31eab26d9ed`;
the complete archive SHA-256 is
`0e8b770a2aedb64c3ef8cc9302ad7ee4168edb1881e3637bc6653f0990c44a06`.

## Almost all larger moduli, with the exceptional set uniform in H

There is also an absolute $\rho>0$ such that for $2\le Q\le X^\rho$
all but $O_D(Q/(\log X)^D)$ moduli in $(Q,2Q]$ have the
short-interval reduced-class prime lower bound uniformly throughout
the needed shifts and all $X^{0.525}\le H\le X$, for every fixed $D$.
Consequently every supported modulus of bounded prime-factor count
outside this exceptional set satisfies the same matching theorem.
For odd $q$ one can avoid a parity lift in this step: keep the
Fibonacci parity of the support witness and count primes in the
chosen class modulo $q$; they are all large and odd. Equivalently one
can discard $q$ too when $2q$ is exceptional, leaving an exceptional
set of the same order of magnitude.

Here the reference parameter $x$ in the minorant is chosen from the
two values $7X/5$ and $11X/5$, so their endpoint ranges $[x/2,x)$
cover all $y=X+H-d$ for the moving shifts $d=o(X)$. Bin $H$ into
dyadic intervals with lower endpoint $h_*$. For each $x$ take
$z=\min(x,\max(2h_*,x^{0.525}))$. Then $H\le z\ll H$ for each
relevant interval, and $2Q\le zx^{-0.525+\epsilon_0}$ eventually
if $\rho<\epsilon_0$. In each bin Alweiss–Luo bounds the sum of the
maximum nonnegative errors over moduli by $O_A(h_*/m^A)$. Excluding
errors larger than $c h_*/(Qm)$ removes $O_A(Q/m^{A-1})$ moduli.
Take $c$ smaller than the absolute long-sum constant to guarantee
primes in every reduced residue; $\varphi(q)\le2Q$. The two reference
parameters and $O(m)$ bins cost a further $O(m)$ factor. Choosing
$A>D+2$ gives the stated common exceptional set. If doubled moduli
are used, take the dyadic range up to $4Q$ as well. Reduce $\rho$
if necessary to have $\log(H/q)\asymp\log X$ in the progression sieve.

### Removing the prime-factor-count restriction for almost all moduli

For almost all $q\in(Q,2Q]$, uniformly for $Q\le X^\rho$, the full
prime-factor count need not be bounded. In every supported class one
still obtains $H/(q\,m^{o(1)})$ inputs, each having $m^{1-o(1)}$
matched witnesses. The same exceptional set works for every compatible
residue and parity and every allowed $H$ at the given $X$. For every
fixed $\epsilon>0$, a stronger constant-order conclusion holds on at
least $(1-\epsilon)Q$ moduli: $c_\epsilon m$ witnesses on
$\delta_\epsilon H/q$ inputs with positive constants independent of $Q$.

Here is the tail estimate for the periods used in both versions:
$\sum_{p>Y}{1\over pP_p}\ll Y^{-1/3}.$
In $P<p\le2P$, every prime whose Fibonacci-pair period is at most
$P^{1/3}$ divides $\prod_{1\le j\le P^{1/3}}F_j$. The logarithm of
this product is $O(P^{2/3})$, hence the number of such primes is
$O(P^{2/3}/\log P)$. Their contribution is at most $O(P^{-1/3})$.
For the others use $1/P_p<P^{-1/3}$ and $\sum_{P<p\le2P}1/p=O(1)$.
Summation over dyadic $P$ gives the bound.

Write $k_Y(q)$ for the number of distinct odd primes up to $Y$ in $q$.
The proportion of $q\in(Q,2Q]$ divisible by $p\le2Q$ is at most
$1/p+1/Q\le3/p$ (integer $Q$). Hence the respective averages of
$k_Y(q)$ and $\sum_{p\mid q,p>Y}1/P_p$ are
$O(\log\log Y)$ and $O(Y^{-1/3})$. Set $Y=\log m$ and
$K=\lceil(\log\log Y)^2\rceil$. Markov's inequality removes at most
$O(Q/\log\log Y+Q Y^{-1/6})$ moduli before both $k_Y(q)\le K$ and
$\sum_{p\mid q,p>Y}1/P_p\le Y^{-1/6}$ hold. Add the exceptional
set for the prime minorant. All these estimates are uniform in $Q$.

For any supported residue, first impose the primes up to $Y$. The
translated rectangle result gives at least $c m^2/B_K^2$ remaining
pairs of the needed input parity. For fixed $t$ a larger prime $p$
spoils at most $4(Cm/P_p+1)$ ordinary indices by Cassini on the
full consecutive ordinary-index band. Summing all squared indices
and large prime divisors removes at most
$C m^2\left(Y^{-1/6}+{\omega(q)\over m}\right).$
The factorial bound and $q\le2X^\rho$ give
$\omega(q)/m=O(1/\log m)$. As $B_K^2=\exp(O((\log\log Y)^2))
=Y^{o(1)}$, the large-prime losses are eventually less than half the
small-prime lower bound. All counts are simultaneous in the forbidden
target residues. The first moment and progression degree estimates
therefore yield $\gg H/(q B_K^4)$ inputs with $\gg m/B_K^4$ matched
witnesses. For fixed $Q$ the conclusion also follows from the
unconditional polylogarithmic-modulus theorem above.

For a prescribed $\epsilon$ instead take $Y$ fixed and
$K=\lceil C_\epsilon\log\log Y\rceil$ with a sufficiently large
$C_\epsilon$. The small-factor exception then has proportion
$<\epsilon/3$. Choose $Y$ sufficiently large, depending only on
$\epsilon$, so that the tail's mean $O(Y^{-1/3})$ times $B_K^2$ is
much smaller than $\epsilon$. This is possible because
$B_K^2=(\log Y)^{O_\epsilon(1)}$. Markov's inequality leaves
at most $\epsilon Q/3$ tail exceptions while keeping the excluded
pair count below one quarter of the small-prime first moment in
pair space. The deterministic $\omega(q)/m$ contribution and the
minorant exceptional proportion are eventually sufficiently small.
Now $B_K$ is constant in $X$ and gives the asserted uniform positive
constants on a proportion $1-\epsilon$ of the moduli.

Alweiss and Luo, [Theorem 2.3](https://arxiv.org/pdf/1707.05437#page=8);
Ford, [*Sieve methods lecture notes*](https://ford126.web.illinois.edu/sieve2023.pdf);
Freyd's period bound, [proof](https://www.mathpages.com/home/kmath078/kmath078.htm).
The analysis uses published prime-distribution and sieve estimates.
