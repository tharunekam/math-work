# An integer short-window tail criterion

For each integer $x$, write $P_x$ for its primorial and $E_x(h)$ for the number of residue classes modulo $P_x$ starting an entirely covered length-$h$ interval. Define
$$
 h_{k,j}(x)=\left\lfloor\frac{x\lfloor\log_2 x\rfloor}{8k(j+2)}\right\rfloor.
$$
The following integer inequality suffices for Erdős 687(iii), R5.H2.R1.H2.
$$
 \forall k\ge2\quad\exists j\ge0\quad\forall x\text{ sufficiently large},\qquad
   2^x E_x(h_{k,j}(x))^{2^j}\le P_x^{2^j}.
$$
For fixed $k,j$ the short window is asymptotic to $\alpha x\log x$ with $\alpha=1/[8k(j+2)\log2]$. The required upper bound on its empty fraction is $\exp(-Tx)$ with $T=(\log2)/2^j$. For each fixed $k$, a rate $c\alpha$ with fixed $c>0$ implies the needed rate for sufficiently large $j$. If the rate is stated for strictly fixed $\alpha$ followed by an ordinary floor, apply it at $\alpha/2$ and use monotonicity in the integer window length.

Take $\epsilon=1/k$ and $\lambda=2^{-(j+2)}$. Then $2\alpha\log(1/\lambda)=\epsilon/4<\epsilon(1-\lambda)$ and $\lambda<T$. Any violation of the catalog power inequality gives a covered interval of length $H=\lfloor x^{1+\epsilon}\rfloor$. The positive short-window estimate forces an empty fraction at least $\exp[-(\lambda+o(1))x]$, contradicting the upper rate. The strict margins allow the extra rounding in $h_{k,j}$.

The finite inference uses $n=\lfloor H/h\rfloor>0$ disjoint length-$h$ blocks. After freezing the primes through $z$, let $B$ be any upper bound for their surviving sites in the original covered interval, and put $u=\lfloor B/n\rfloor$. If $u\le\#F$ for $F=\{p:z<p\le x\}$, one of the blocks has $m\le u$ residual sites. Bijections from $m$ selected tail primes to the $m$ sites create $m!$ labelled completions. At prime $p$ a single colour has at most $\lceil h/p\rceil$ recipients. Therefore
$$
 E_x(h)(h+x)^m\ \ge\ m!\prod_{p\in F}p.
$$
Since $t!/(h+x)^t$ decreases through $u\le\#F\le x$, the same inequality holds with $u$ in place of $m$. The strict reverse inequality rules out the long covered interval. For $z=\lfloor\lambda x\rfloor$, the Banks–Ford–Tao row bound gives $B\le(2/\epsilon+o(1))H\log(1/\lambda)/(\log x)^2$; hence $u\le(1/4+o(1))x/\log x<\#F$. The completion costs $o(x)$ in the logarithm, and freezing the early profile costs $(\lambda+o(1))x$. [Banks, Ford and Tao, §2.3](https://ford126.web.illinois.edu/wwwpapers/gaps-model.pdf#page=10)

The previous R1 Fourier sublevel reduction tests two thresholds at a single length of order $x^{1+\epsilon}$. The R5 parent removes the quadratic case and covers with a sufficiently small product of active primes. This criterion concerns exact zeros at a different window length. The condition is unproved. The source and priority audits are scoped to visible records.
