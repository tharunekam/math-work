# Explicit polynomial bounds for the prime Jacobsthal cutoff

For $x\ge2$ the proposed bounds are $Y(x)\le 2^{14}x^{16}$ and $Y(x)\le 2^{15}x^{15}$. Their formal compositions await kernel verification.

## One exceptional prime

A core term selects at most $r_j$ primes from block $j$. An extra term selects one additional prime in a single block. Extending a pre-existing extra term appends a core choice. Extending a core term can create one extra choice. Induction therefore allows a single exceptional prime across the whole term. Put $B=2^{2^m}\le(2x)^2$. All monomial moduli satisfy

$$d\le D=2x\prod_{j<m}\min(x,2^{2^{m-j}})^{r_j}.$$

The leading factors cover the seed and the one exceptional prime. The two disjoint squarefree families contain at most $D$ products by unique factorization, so CRT rounding costs at most $D$.

## Sixteenth power

Take $r_j=4+2\lfloor j/2\rfloor$ and $A_m=\sum_{j<m}r_j2^{m-j}$. Finite induction gives $3A_m+28+6m-2(m\bmod2)=28\cdot2^m$. The initial two terms contribute $6\cdot2^m$, so three times the remainder is at most $10\cdot 2^m$. The first two prime caps are at most $x$. Thus $D^3\le 2^3x^{27}B^{10}\le2^{23}x^{47}$.

For $n=6k\ge6$, Bernoulli yields
$$(1-1/(n-1))^3(1-1/(n+1))^3\ge\frac{n-4}{n-1}\frac{n-2}{n+1}\ge\frac{n-5}{n+1}.$$
The last comparison has numerator difference three. Complete the last pair through $6K+1\in[x,x+5]$. The right-hand products telescope. Composite factors and any extra endpoint only decrease the product. Incorporating the factors at two and three gives $q^3\ge1/[27(x+5)]\ge1/(108x)$, where $q$ is the full prime density. The original paired factorial estimate leaves $q/16$. With $H=2^{14}x^{16}$, $(Hq/16)^3/D^3\ge128/108>1$. Every interval of $H$ sites contains a survivor.

## Fifteenth power

Each block has reciprocal mass at most $3/2$. From the third scale onward every prime is at least seventeen. For $v=1/p$, $(1-v)(1+17v/16)\ge1$. The tilted product is at most $\exp(51/32)<5$, using $e\le68/25$ and $68^{51}<5^{32}25^{51}$. The two smaller blocks are subsets of $\{3\}$ and $\{5,7,11,13\}$. They also retain density at least $1/5$, hence so does every even Bonferroni sum $u_j$.

Set $r_j=4+2a$ with $a=\lfloor\max(j-1,0)/2\rfloor$. The elementary symmetric moment inequality and $(5+2a)!\ge120\cdot42^a$ give $(u_j-l_j)/u_j\le(81/256)(3/56)^a$. There are three initial terms at rank four and two at each larger even rank. The total loss is at most $(81/256)(1+2\cdot56/53)=13365/13568<127/128$, leaving $q/128$.

Here $3A_m+22+6m=26\cdot2^m+2((m-1)\bmod2)$ for $m\ge1$. Removing the same first two terms leaves three times the remaining sum at most $8\cdot2^m$. Consequently $D^3\le2^3x^{27}B^8\le2^{19}x^{43}$. The odd factors satisfy $(1-1/s)^2\ge(s-2)/s$, which telescopes over every odd $3\le s\le x$. With the factor at two, $4xq^2\ge1$. Set $H=2^{15}x^{15}$, giving $(Hq/128)^6/D^6\ge16x>1$. Each interval of $H$ sites contains a survivor.

The independent arithmetic program checks the two exact finite exponents, actual rational moment sums in every prime block up to 4096, both prime density estimates, the cubed moduli and both strict survivor inequalities. The W402 worker independently reviewed both arguments.
