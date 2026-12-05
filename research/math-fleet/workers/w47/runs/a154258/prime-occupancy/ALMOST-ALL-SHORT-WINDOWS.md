# Matched Sun witnesses in almost all short windows

Write $m=\log X$ and fix separated positive power bands for the ordinary and squared Fibonacci summands, with upper exponents strictly below one and with disjoint index ranges. For integer window starts $y\in[X,2X]$, the possible pairs of indices over the entire dyadic range number $O(m^2)$. Their distinct shifts $d=F_s+F_t^2$ are $o(X)$. Windows can have length smaller than these shifts.

Fix $\delta>0$, $A>0$ and $L>0$. Except for $O_{A,L,\delta}(X/m^L)$ integer starts $y$, the following conclusions hold **simultaneously** for all $X^{1/15+\delta}\le H\le X$, all $q\le m^A$, every supported residue modulo $q$ and every compatible input parity. Put $M=\operatorname{lcm}(2,q)$, $k=\omega_{\mathrm{odd}}(q)$ and $B=6\cdot3^k$. In $(y,y+H]$ at least
\[
 \gg {H\over M\log(2B)}
\]
inputs of that class/parity each have at least
\[
 \gg {M\over\varphi(M)}\,{m\over B^2}
\]
representations $n=p+F_s+F_t^2$ in the prescribed bands forming a matching in both indices. The represented primes are distinct and odd. All residue classes in both compatible parities are supported for $q$ with at most 35 distinct odd prime factors by the existing finite covering exclusion. Then both bounds are optimal up to constants, $H/q$ and $\log X$.

For the two input parities without any further congruence requirement, the corresponding conclusion holds in all $X^{1/20+\delta}\le H\le X$ outside $O_{L,\delta}(X/m^L)$ starts. Thus almost every such starting point has $\gg H$ integers of **each** prescribed parity with $\gg\log X$ matched prime witnesses in every one of those windows.

## Prime supply for progressions

Koukoulopoulos' 2015 Theorem 1.3 gives the following quantitative lower bound. With $x\ge h\ge2$ and $Q^2\le h/x^{1/15+\epsilon}$, all but $O_{T,\epsilon}(Qx/(\log x)^T)$ integer pairs $(q,z)$, $q\le Q$, $z\le x$, satisfy
\[
 \sum_{z<p\le z+h,\ p\equiv a\pmod q}\log p \ge c_\epsilon h/\varphi(q)
\]
for every reduced class $a$. This is the quantitative statement in the theorem itself. [D. Koukoulopoulos, *Primes in short arithmetic progressions*, Theorem 1.3, p. 3](https://dms.umontreal.ca/~koukoulo/documents/publications/shortaps.pdf#page=3) · [DOI](https://doi.org/10.1142/S1793042115400035).

Use $x=3X$, $Q=\lceil2m^A\rceil$, and a dyadic list of integer widths $h$ with $H/3\le h\le H$ for each desired $H$ (rounding only changes absolute constants). Take $0<\epsilon<\delta$. The level condition holds uniformly for large $X$. For every possible Fibonacci shift $d$ substitute $z=y-d$; this is a positive integer below $3X$ and translation does not enlarge cardinalities. Union over all $O(m^2)$ shifts and $O(m)$ widths, and project discarded pairs onto $y$. The total is $O(QX m^{3-T})$. Taking $T>A+L+4$ gives the claimed simultaneous exceptional set. This includes the lifted moduli $M\le2m^A$. On each remaining window all admissible edges have $\gg H/(\varphi(M)m)$ available primes, since the primes under consideration are comparable with $X$.

The one- and two-form sieve upper bounds and combinatorial arguments of [the concentration theorem](MATCHING-CONCENTRATION.md) hold on every such window since $\log(H/M)\asymp_\delta\log X$; all deterministic bounds on the shifts are unchanged. Applying the lower bound for the chosen subwidth, or directly applying the complete matching conclusion to that subwindow and including it in $(y,y+H]$, proves the assertion.

## Prime supply for each parity without a progression

Jia's theorem gives the expected-order lower bound, with an explicit factor $0.005$, for primes in $(u,u+u^{1/20+\epsilon})$ for all but $O_{T,\epsilon}(X/m^T)$ integers $u$ on any dyadic scale comparable with $X$. [C. Jia, *Almost all short intervals containing prime numbers*, Acta Arithmetica 76 (1996), main theorem, p. 21](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf#page=1) · [DOI](https://doi.org/10.4064/aa-76-1-21-84).

Set $\alpha=1/20+\epsilon$ with $0<\epsilon<\delta$. For $u$ in the needed range $X/2\le u\le4X$ let $D=C X^\alpha$ bound every $u^\alpha$. Cover this range by a bounded number of dyadic intervals and let $\mathcal E$ be their combined exceptional set. For an integer subwindow width $h\gg X^{1/20+\delta}$ and translated start $z$, sum the number of exceptional integers in $[z,z+h/2]$ over all $z$ in the needed range. This sum is at most $(h+1)|\mathcal E|$. Hence only $O(|\mathcal E|)$ starts have more than $h/8$ such exceptions. At each other start there are $\gg h$ good integers $u$ in the first half. Each contributes $\gg X^\alpha/m$ primes by Jia. The primes lie in $(z,z+h]$ because $D<h/2$, and each prime can arise from at most $D+1$ different $u$. The translated window therefore contains $\gg h/m$ distinct primes. Union over the same $O(m^2)$ shifts and $O(m)$ dyadic widths, then take $T>L+4$.

Every prime in these translated windows is odd. Choosing a box family of the required shift parity for each of the two input parities therefore requires no prime progression theorem. The same sieve and incidence bounds give the stated $\gg H$ inputs and $\gg m$ matched primes for each parity.

## An almost-all-moduli extension

For fixed $\rho>0$ with $1/15+2\rho+\delta<1$, the progression transfer holds on $Q<q\le2Q$, $Q\le X^\rho$, for all $X^{1/15+2\rho+\delta}\le H\le X$. Union over shifts and widths while retaining the modulus coordinate. At most $O_T(QX/m^T)$ pairs $(q,y)$ fail the simultaneous prime supply; for odd $q$ also discard $(q,y)$ when $(2q,y)$ fails. The sieve still has $\log(H/q)\asymp_\delta m$. Intersect with the density-one good-modulus set from [the concentration theorem](MATCHING-CONCENTRATION.md). Off $o(Q)$ moduli, after discarding at most $O_L(X/m^L)$ starts for each retained modulus, the conclusion there holds with $K=\lceil(\log\log\log m)^2\rceil$ in place of the full prime-factor count. Markov applied to the pair exceptional count justifies this last separate-modulus formulation.

The exponents in these statements concern almost all starting integers. The separate published Alweiss–Luo minorant used for **every** start gives the previously recorded threshold $X^{0.525}$.
