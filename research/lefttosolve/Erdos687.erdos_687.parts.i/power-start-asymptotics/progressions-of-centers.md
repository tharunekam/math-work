# An arithmetic progression of polynomial centers with full-size composite intervals

Fix $B>0$ and $\epsilon>0$. For every sufficiently large $X$ at least $X^{1-\epsilon}$ primes $s\in[X/2,X]$ have the following property. Set
$$J=\lfloor(\log_2 X)^B\rfloor,\qquad
G(X)=\log X\,\frac{\log_2 X\,\log_4 X}{(\log_3 X)^2}.$$
For every $0\le j\le J$ and every integer $|t|\le c_{\epsilon,B}G(X)$, the integer
$$s^2+j(s-1)(s-2)+t$$
is composite. Thus a single prime input gives an arithmetic progression of an increasing number of prescribed centers with the full classical Rankin halfwidth about each center. Both the count of inputs and the halfwidth hold at every sufficiently large $X$. The classes, prime counts and constants here are paper deductions.

## Why the main repairs also agree

Use $P_j(T)=T^2+j(T-1)(T-2)$. All members satisfy $P_j(1)=1$ and $P_j(2)=4$. Take $x=\eta\log X$ and $z,y$ as in [the simultaneous polynomial construction](simultaneous-prime-inputs.md). That construction removes one prime divisor of every exceptional modulus from Alford–Granville–Pomerance, using a set $E$ of bounded size. At zero-class primes through $\log x$ and in $(z,x/4]$ outside $E$ impose $s=1$. At middle primes in $(\log x,z]$ outside $E$ impose $s=2$. For every $j$ the same two attacks on $u=t+1$ remove $u=0$ modulo each zero-class prime and $u=-3$ modulo each middle prime. In particular the common residual offset set is counted once.

As in the companion proof, apart from $O_E(y/z+1)$ offsets meeting omitted large zero-class primes, every residual $u\ne0$ is $z$-smooth in absolute value or has the form $\pm m\ell$ with $\ell>x/4$ prime and $m<\log x$ supported on $E$. The two-class upper sieve bounds the total number of nonsmooth residual offsets by $O_{E,B}(x/\log x)$. If $\ell\notin E$, prescribe $s=1\bmod\ell$. Each such $\ell$ was previously unused since the original cover stopped at $x/4$. Every polynomial now has $P_j(s)+t\equiv 1+t=u\equiv0\bmod\ell$. At most $O_E(y/x+1)$ offsets in the interval can have a factor $\ell\in E$ greater than $x/4$. The labels $\ell\le y+1$ cost $O_{E,B}(x)$ in the logarithm altogether.

Choose $c_1$ small in $z=x^{c_1\log_3 x/\log_2 x}$, depending on $B$. For any prescribed fixed $D>0$ this gives
$$\#\{1\le v\le y+1:P^+(v)\le z\}\ll_D y/(\log y)^D.$$
For detail put $U=\log(y+1)/\log z$ and $\sigma=1-(\log U)/(2\log z)$. Rankin's product bound gives $(y+1)^\sigma\prod_{p\le z}(1-p^{-\sigma})^{-1}$. The first factor divided by $y+1$ equals $\exp(-U\log U/2)=(\log x)^{-1/(2c_1)+o(1)}$. The log of the Euler product is at most $\log_2 z+O(1)+O(\sqrt U\log U)$: use $p^{1-\sigma}-1\le(1-\sigma)(\log p)\sqrt U$, Mertens' bound on $\sum_{p\le z}\log p/p$, and convergence of the prime-power remainder for $\sigma\ge3/4$. Since $\sqrt U\log U=o(\log_2 x)$, choosing $1/(2c_1)>D+2$ suffices.

Take $D>B+5$. The exceptional offsets (smooths, omitted large zero-class multiples, and multiples of omitted $\ell>x/4$) now number
$$O_{B,E}\big(y(\log y)^{-D}+y/z+y/x+1\big).$$
Even after multiplication by $J+1\ll_{\eta,B}(\log x)^B$, they total $o(x/\log x)$. The common main labels are already fixed and every subsequent polynomial-specific repair avoids them.

## Uniformity for the remaining quadratic polynomials

For a remaining $(j,t)$ put $Q(T)=P_j(T)+t$. Its coefficients have size $O(y+J+1)=x^{1+o(1)}$ uniformly. Choose a primitive nonconstant irreducible integer factor $R$ with positive leading coefficient, dividing $Q$ in $\mathbb Z[T]$ after its content is accounted for. The coefficients of $R$ are $x^{O(1)}$: every complex root of $Q$ has magnitude $O(y+J+1)$ by the elementary root bound, the leading coefficient of $R$ divides $1+j$, and its other coefficients are elementary symmetric functions of at most two roots times that leading coefficient. Thus the companion simple-root product argument applies uniformly even when $Q$ has a repeated root. Take the starting evaluation point beyond a sufficiently large constant times the maximum absolute coefficient of $R$; then $R(v)\gg v^{\deg R}$ uniformly for greater positive $v$. This gives a fresh repair prime $\le x^{O(1)}$ while forbidding every prime through $x$, all previous common and specific labels, $E$, and the prime divisors of $Q(0)$ when $Q(0)\ne0$. All selected roots are units. For $Q(0)=0$, the prime input $s$ itself divides $Q(s)$ and its cofactor is greater than one.

The uniform total logarithm of the coprime CRT modulus is $O_B(x)$. Use the same exceptional-modulus avoidance and the two weighted progression estimates at $X$ and $X/2$ as in [the companion proof](simultaneous-prime-inputs.md). Choosing $\eta$ sufficiently small gives at least $X^{1-\epsilon}$ primes in the required common class. All selected row primes are polynomial in $\log X$, whereas each $P_j(s)+t$ exceeds a constant times $X^2$. This ensures proper compositeness at every site. The center spacing $(s-1)(s-2)$ also exceeds twice the chosen halfwidth.

The input progression can be fixed in advance. For any reduced class $\alpha\bmod M$, choose a fixed positive representative $a$ and fixed $b>a$, replacing the polynomials by $T^2+j(T-a)(T-b)$. The two common values become $a^2,b^2$. Include the divisors of $a$ in $E$ and retain the prescribed prime-power congruences at $M$ exactly as in the preceding note.
