# Long coprimality gaps after a general polynomial value

Let $P\in\mathbb Z[T]$ be nonconstant with positive leading coefficient. For positive $n$ write $j_P(n)$ for the least positive length such that, after every positive polynomial value $P(s)$ with $s\in\mathbb N$, some integer in this length of consecutive sites is coprime to $n$. For arbitrarily large squarefree $n$,

$$j_P(n)\gg_P \log n\,\frac{\log_2 n\,\log_4 n}{(\log_3 n)^2}.$$

In particular no such fixed polynomial permits a uniform logarithmic upper bound. The stronger one-denominator-power estimate for $P(T)=T^d$ uses the Maier–Rassias precover; the result here needs only a two-residue classical Rankin construction and an upper-bound sieve. The polynomial in this problem specifies the **starting point** of an ordinary consecutive interval. Kalmynin and Konyagin's [polynomial analogue](https://arxiv.org/abs/2302.00459) instead puts the polynomial on the site index in $a+f(i)$.

## A supply of inexpensive repair primes

Fix $A,C,D>0$. For each $1\le t\le x^A$, after excluding every prime through $Cx$ and any additional $D x/\log x$ prime labels, there is a fresh prime $q\le x^{O_{P,A}(1)}$ and an integer $v$ such that $P(v)+t\equiv0\pmod q$. All constants in this assertion are uniform over these $t$ and excluded sets.

First suppose $Q(T)=P(T)+t$ is squarefree over $\mathbb Q$. Fix a positive integer $b$ large enough that $P$ is positive there and the leading-coefficient asymptotic gives $P(z)\ge c_P z^d$ for every $z\ge b$, writing $d=\deg P$. Set $c=Q(b)>0$, and take $D_t$ to be the positive absolute value of the product of the discriminant and leading coefficient of $Q$ (use discriminant 1 at degree 1). Its size is polynomial in $x$. Consider

$$F(j)=Q(b+c^2D_t j)/c.$$

This is an integer polynomial, and $F(j)\equiv1\pmod{cD_t}$. Every prime dividing a value of $F$ consequently avoids $cD_t$. At such a prime $Q$ has at most $d$ simple roots. The argument $b+c^2D_tj$ is an invertible change of variable modulo every prime power, so the congruence $F(j)\equiv0\pmod{q^a}$ also has at most $d$ solutions modulo $q^a$. The bounds $F(j)\gg_P j^d$ and $|F(j)|\le x^{O_{P,A}(1)}$ hold for $1\le j\le N=\lceil x\log^2 x\rceil$. For the lower bound use $P(b+c^2D_t j)/c\ge c_P(c^2D_t j)^d/c$.

Therefore $\log\prod_{j\le N}F(j)\ge dN\log N-O_P(N)$. By counting roots, the contribution of each prime is at most $dN\log q/(q-1)+d\log\max_{j\le N}F(j)$. Mertens' estimate and Chebyshev's prime count bound the contribution of all primes through $Cx$ by $dN\log x+O_{P,A,C}(N)$. The additional excluded primes contribute $O_{P,A,C,D}(N)$ in total. There is an unexcluded prime factor, which gives the required root and size bound.

Only finitely many $t$ have a non-squarefree polynomial $P(T)+t$ in characteristic zero: a multiple root is a root of the fixed derivative $P'$ and imposes $t=-P(\alpha)$. For each exceptional integer $t$ choose a primitive nonconstant irreducible integer factor of $P(T)+t$ with positive leading coefficient. This fixed factor is squarefree and divides $P(T)+t$ over $\mathbb Z$ by Gauss's lemma, with any content retained in the other factor. Apply the preceding product argument to that factor. These finitely many choices preserve uniformity.

## The two residues

Choose fixed positive $a,b$ with $A_0=P(a)>0$ and $h=P(b)-P(a)\ne0$. Use the classical parameters

$$z=x^{c_1\log_3 x/\log_2 x},\qquad y=c_2x\log x\log_3x/(\log_2x)^2,$$

with small fixed positive $c_1,c_2$. In what follows $t$ ranges from 1 to $\lfloor y\rfloor$. Impose $s\equiv a$ on all primes through $\log x$ and in $(z,x/4]$, and $s\equiv b$ on primes in $(\log x,z]$. Write $u=t+A_0$. The first family covers every $u$ divisible by one of its primes, and the second covers every $u$ for which $u+h$ has such a factor. Any remaining $u$ is $z$-smooth or prime above $x/4$, since the cofactor of any larger prime is below $4(y+A_0)/x<\log x$. Choosing $c_1$ small makes the smooth contribution $O(y/\log^5 y)$, for example by Lemma 2.1 in [Ford, Heath-Brown and Konyagin](https://arxiv.org/abs/1411.6543).

The possible surviving primes number
$$\ll_P\frac{y}{\log y}\prod_{\log x<p\le z}\left(1-\frac{1}{p-1}\right)
\ll_P \frac{x}{\log x}.$$
For the standard upper-sieve step set $T=y^{1/20}$. Remove residue zero for all primes through $T$ and also residue $-h$ for $\log x<p\le z$. For large $x$, the latter primes exceed every divisor of $h$ and satisfy $z<T$; there are two distinct removed residues. All desired primes exceed $x/4>T$. The Selberg upper-bound sieve of dimension at most two at fixed large level parameter (for instance level $T^{10}$) bounds the count by a constant times $y$ times the local density product, plus $O(y^{1/2}(\log y)^{O(1)})$. Divisibility by a squarefree product $m$ gives the exact interval remainder $O(2^{\omega(m)})$ by CRT. The sieve-weighted total error has the displayed polylogarithmic factor by the divisor bound on average. The local product equals $\prod_{p\le T}(1-1/p)\prod_{\log x<p\le z}(1-1/(p-1))$. This gives the two displayed estimates by Mertens. It is the fixed nonzero-shift version of the two forbidden residues in Ford–Heath-Brown–Konyagin's Lemma 2.2 and first step of Lemma 4.1.

Assign every remaining $t$ a fresh polynomial-size label using the first part, always avoiding the primes through $x$ and earlier repair labels. Extend the root congruences to any unused prime through $x$ arbitrarily. CRT provides arbitrarily large positive $s$, so $P(s)>0$. The squarefree product $n$ of the primes through $x$ and the repair labels has $\log n\asymp_P x$ and every one of $P(s)+1,\ldots,P(s)+\lfloor y\rfloor$ shares a factor with $n$. This proves the bound. The same proof gives the corresponding rank version $\max_{\omega(n)=k}j_P(n)\gg_P k(\log k)^2\log_3 k/(\log_2 k)^2$ for all sufficiently large $k$.
