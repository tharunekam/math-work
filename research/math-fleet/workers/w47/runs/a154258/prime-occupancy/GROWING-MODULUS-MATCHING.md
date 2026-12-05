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

Alweiss and Luo, [Theorem 2.3](https://arxiv.org/pdf/1707.05437#page=8);
Ford, [*Sieve methods lecture notes*](https://ford126.web.illinois.edu/sieve2023.pdf);
Freyd's period bound, [proof](https://www.mathpages.com/home/kmath078/kmath078.htm).
The analysis uses published prime-distribution and sieve estimates.
