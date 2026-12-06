# The number of large prime divisors required by an actual signed gap

For each $0<s<\tau$, $s\le1$, put $d=s/2$; $\tau$ is the closed Brunel reference constant. The accepted W388 signed-margin theorem retains $mW/2$ old survivors for a positive fixed margin $m$ and
$$
 W=\frac{N\log\log x}{(\log x)^2},\quad
 N=\left\lfloor\frac{(x/(\log x)^d)^2}{\log(x/(\log x)^d)^2}\right\rfloor .
$$
Brunel's original reference progression bound, after restricting to the cutoff-$x$ survivors, charges at most $35N/(x\log x)$ old survivors per prime $q>x$. Consequently every collection of at most $(m/140)x\log\log x/\log x$ extra prime rows leaves at least $mW/4$ survivors. This strengthens the previously accepted fixed cardinality budget by the growing factor $\log\log x$.

For every sufficiently large $x$, for every positive modulus $n$ and every signed start $A$ for which $A,\ldots,A+N-1$ are all noncoprime to $n$, one therefore has
$$
 \#\{q>x:q\mid n,\ q\text{ prime}\}>
 c_s\,\frac{x\log\log x}{\log x}.
$$
The individual divisor condition is stronger than a total upper bound on the general Jacobsthal function. In terms of arbitrary interval length $y$, choose a constant multiple of $\sqrt y(\log y)^{1+s/2}$ small enough that $N\le y$ with $N\asymp y$. This forces $\gg_s \sqrt y(\log y)^{s/2}\log\log y$ distinct divisor primes above $c'_s\sqrt y(\log y)^{1+s/2}$. The same proof counts only rows hitting surviving sites. The displayed native theorem counts all such divisor primes.

The source builds on the retained W388 theorem at verifier f86d75243d21657fd31c9225418bbffeef23a626. The uniform progression sieve, stock constants and signed residue calculation are from François Brunel's native archive 12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2 and OpenAI's pinned Jacobsthal proof. The new module and independent exact gate are a candidate until its own exit-zero receipt arrives. This gives no matching order of growth for the full prize.


## The size of an individual witness modulus

For $n\ge2$, each of the distinct divisor primes $q>x$ contributes at least $\log x$ to $\log n$. At the above scale, every avoiding interval of $y$ sites therefore requires
$$
 \log n\gg_s\sqrt y\,(\log y)^{1+s/2}\log\log y.
$$
Equivalently, if $j(n)$ is the least block length that always contains a unit modulo $n$, then
$$
 j(n)\ll_s \frac{(\log n)^2}
 {(\log\log n)^{2+s}(\log\log\log n)^2}
$$
for sufficiently large $n$. Indeed put $y=j(n)-1$. If $y\le\log n$, the conclusion is immediate. Otherwise $\log y\ge\log\log n$ and $\log\log y\ge\log\log\log n$, and squaring the preceding inequality gives the result. Constants depend on the fixed subcritical $s$. Since the generic signed exponent is available for every $s<\tau$, the extra iterated logarithm at any fixed interior exponent is also implied by choosing a slightly larger exponent. The individual-prime size condition carries the additional structural information.
