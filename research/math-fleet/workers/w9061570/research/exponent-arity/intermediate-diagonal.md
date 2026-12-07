# A gap of three from arity sixteen onward

Let an A067599 fixed point have $k$ distinct prime factors, with largest prime $q$ of multiplicity $e$. Then $e\leq k-3$ whenever $k\ge16$. The [existing rank bound](../structure/terminal-span.md) gives $e\leq k-2$. The [ordered-gain argument](ordered-terminal-bounds.md) excludes equality for every $k\ge20$. The four remaining arities admit a smaller finite check.

For $k=16,17,18,19$, set $e=k-2$. The product bound for $\eta_p(a)=10p^{a-1}/D(a)$ gives $q^{k-3}<150\cdot10^{2k-2}$, since $D(e)=100$. The inequality $1500^{k-3}\ge150\cdot10^{2k-2}$ holds in all four cases, so only primes below 1,500 need consideration. Every exponent is below 160 because $\eta_p(a)\ge2^{a-1}/a$, and $2^{159}/160$ already exceeds $15\cdot10^{36}$. This lower bound increases with $a$.

For a designated first prime $p$ and $k-2$ interior primes $T$, the same decimal budget implies
\[
\prod_{x\in\{p\}\cup T}\eta_x(a_x) <
\frac{p+1}{p}\,10^k\,\frac{D(q)D(e)}{10q^e}\prod_{t\in T}\frac{D(t)}{t}.
\]
The final decimal digit implies that 2 occurs precisely when $2\mid e$ and 5 occurs precisely when $5\mid e$. The first reader chooses interior primes in increasing numerical order and bounds the remaining gain by the largest still available gains. The second chooses primes in decreasing order of gain and bounds the remaining choices by consecutive segments of its prefix products. Each retained exponent choice is tested by multiplying the actual primes and concatenating their actual decimal blocks.

| $k$ | $e$ | Eligible prime supports | Full exponents tested | Largest prime tested | Fixed points |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 16 | 14 | 16,560,323 | 22,348,147 | 211 | 0 |
| 17 | 15 | 537,654 | 547,358 | 199 | 0 |
| 18 | 16 | 34,570 | 38,850 | 181 | 0 |
| 19 | 17 | 114 | 114 | 173 | 0 |

Both implementations recover the same counts and maximum integers. Run the adjacent Node module to repeat the checks. This is a finite integer certificate for the four arities. A formal Lean proof of the finite enumeration remains open.
