# Prime powers in a fixed point of the decimal encoding

Let $n\ge2$ be fixed by the original increasing-prime encoding. Write $k=\omega(n)$ for its number of distinct prime factors, $e_p$ for their exponents and $S=\sum(e_p-1)=\Omega(n)-k$. Put $E=n/\operatorname{rad}(n)$, and let $H=\prod_{e_p\ge2}p^{e_p}$ be the largest powerful divisor of $n$. Then
$$
10^k<E<\frac{3}{20}\,600^k,\qquad H\le E^2.
$$
In particular the squarefree part consisting of the singleton primes has size $n^{1-o(1)}$ along every unbounded sequence of fixed points. If $t$ counts distinct repeated primes, then $t=O(k/\log k)$ as $k\to\infty$. The sharper logarithmic bounds are
$$
\log E\le k\log100+O\!\left(\frac{k\log\log k}{\log k}\right),\quad
\log H\le(2\log100+o(1))\frac{\log n}{\log\log n}.
$$

## Decimal widths

Let $D(a)=10^{\mathrm{digits}(a)}$ and $W=\prod_{p\mid n}(D(e_p)/10)$. The leading block is less than $(p_1+1)D(e_{p_1})$ after allowing the remaining digits as an arbitrary fractional suffix. Each later prime width is at most $10p$. Dividing the size of the full encoding by the product of the distinct primes gives
$$
E<15\cdot100^{k-1}W.
$$
The opposite inequality is strict as well. The initial positive exponent makes the first block larger than $p_1 D(e_{p_1})$, and every later prime occupies a place of width greater than itself. Hence $E>10^kW\ge10^k$. In particular $\log E$ grows at least linearly in $k$. For every positive exponent, if $j=\mathrm{digits}(e)-1$ then $1+9j\le10^j\le e$. Consequently $W^9\le10^S$. The multiplicity theorem gives $S<7k$, and $10^7<6^9=10{,}077{,}696$, so $W<6^k$. The explicit inequality follows. Every repeated exponent satisfies $e\le2(e-1)$, giving $H\le E^2$.

## Sharper growth rate

The increasing list of the $t$ distinct repeated primes is termwise at least $2,3,\ldots,t+1$, whence $(t+1)!\le E<600^k$. The elementary estimate $t!\ge (t/2)^{\lfloor t/2\rfloor}$ implies $t=O(k/\log k)$, by treating $t<\sqrt{k}$ first. Also $D(e)/10\le e$; only the $t$ repeated primes can give factors other than one. The arithmetic-geometric mean inequality gives
$$
\log W \le t\log(1+S/t) \le t\log(1+7k/t).
$$
Take the expression as zero when $t=0$. It increases with $t>0$, so inserting the upper bound for $t$ gives $\log W=O(k\log\log k/\log k)$. The original estimate for $E$ proves its upper bound with leading coefficient $\log100$. Finally $(k+1)!\le\operatorname{rad}(n)\le n$, so the elementary factorial estimate $\log(k!)=k\log k+O(k)$ implies $k\le(1+o(1))\log n/\log\log n$. Subsequences of bounded $k$ have bounded $H$ by the explicit inequality.

The `fixed_radical_bound` Lean declaration states the explicit inequality as $20n<3\cdot600^{\omega(n)}\operatorname{rad}(n)$, using the canonical Mathlib product of distinct primes. The two preceding public declarations convert the registered excess count to the length of Mathlib's prime-factor list. The asymptotic estimates above are ordinary mathematical deductions.
