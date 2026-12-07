# Negligible mass from a nonresonant band of finite prime patterns

These estimates sharpen the cylinder calculation in the companion note. The bound for a full band uses finite differentiability only at its last step. It leaves both resonant parents and parents at other displacement scales untreated.

Fix $x\in(0,1)$, constants $0<c<C$, and $\rho>0$. Let $m\to\infty$ be the common prime cutoff. A pattern $d$ selects exactly the prime divisors of a squarefree $d\mid\prod_{p\le m}p$ among the primes through $m$. Write $C_{d,m}$ for that event and $r=r(d)=\varphi(d)/d$. The integer $d$ can be arbitrarily large relative to $m$. Consider
$$
 c/m\le r-x\le C/m,\qquad A=\frac{r}{r-x}.
$$
Call a pattern nonresonant when $|a-A|\ge\rho$ for every prime $a>m$. Only $a\le C_1m$ need be tested, for a sufficiently large fixed $C_1$ depending on $x,c,C$. Take $h=\eta/m^2$ with $\eta>0$ sufficiently small in terms of the fixed constants. Let $J=[x-h,x+h]$.

**Conditional estimate.** Uniformly for all such nonresonant patterns,
$$
\mathbb P(X\in J\mid C_{d,m})
 \ll_{x,c,C,\rho,\eta} \frac{\log\log m}{m\log m}.
$$
For arbitrary patterns with $r-x\ge c/m$, without a separation condition, the weaker bound $O_{x,c,\eta}(1/m)$ holds. Thus the cylinder based at a squarefree $m$ with $d=m$ and $r(m)-x\ge c/m$ contributes $O_{x,c,\eta}(h/\log m)$ unconditionally. These bounds include every configuration of the larger primes.

**Consequence at a finite derivative.** If $F$ has a finite derivative at $x$, the combined contribution from all nonresonant patterns in this band is
$$
\mathbb P(X\in J,\ \text{the pattern belongs to the nonresonant band})
\ll_{x,c,C,\rho,\eta,F'(x)} h\,\frac{\log\log m}{\log m}=o(h).
$$
Indeed the unconditional mass of the entire band of patterns is $O(1/m)$. The tail loss is at most $U_m=\sum_{p>m}B_p/p$, independent of the pattern, with $\mathbb E U_m\ll1/(m\log m)$. Except with probability $O(1/\log m)$ the loss is at most $1/m$. The contributions from these configurations lie in $[x-1/m,x+C/m]$, whose total mass is $O(1/m)$ by differentiability. Multiply the band probability bound by the uniform conditional estimate.

## A tail estimate away from its starting value

For a tail of independent prime factors starting from $v$, suppose $d_0=v-x>2h$ and $v$ is bounded away from zero. Some initial primes have been conditioned absent or included in $v$; the free tail is over primes above a cutoff. If it hits $J$, its least selected prime $s$ must satisfy $s\ge v/(d_0+h)\gg_x1/d_0$, because selecting $s$ already lowers the product to at most $v(1-1/s)$. Take a dyadic shell $(P,2P]$ containing this first prime. Factors from the cutoff to $P$ must be absent. Endpoints have no effect on this partition if adjacent half-open shells are used consistently.

Use the Bernoulli insertion/deletion identity from the companion note and mark a selected prime in this shell. After deleting the marked prime, let the product be $w$. Possible integers $s$ with $w(1-1/s)\in J$ lie in an interval of length $O_x(hP^2)$, since $w\ge x/2$. Brun–Titchmarsh with modulus $1$ bounds the number of candidate primes by
$$
 O_x\!\left(1+\frac{hP^2}{\log(2+hP^2)}\right).
$$
Multiplying by the insertion odds bounds the marked shell contribution by $O_x(P^{-1}+hP/\log(2+hP^2))$. A bound by all integers, $O_x(P^{-1}+hP)$, also holds. [Montgomery and Vaughan, *The large sieve*, Theorem 2.](https://doi.org/10.1112/S0025579300004708)

For $P\ge 4/d_0$, the deletion only raises the value by at most $1/P$. On a hit the new product $w$ satisfies $w\le x+h+1/P$. Thus $v-w\ge d_0-h-1/P\ge d_0/4$. The absent smaller primes imply the remaining sum $U_P=\sum_{p>P}B_p/p$ is at least $d_0/4$. This condition is imposed before dropping the restriction that all preceding primes be absent. In the deletion identity the deterministic bound on the number of eligible primes can consequently be multiplied by $\mathbb P(U_P\ge d_0/4)$. The exponential-moment estimate from the companion note yields
$$
\mathbb P(U_P\ge d_0/4)\ll\exp\{-d_0 P\log\log P/8\}.
$$
This remains true if some initial free primes above $P$ are excluded. Summing the finitely many dyadic shells at $P\asymp_x1/d_0$ and the geometrically damped larger shells gives
$$
\mathbb P(X\in J\mid\text{fixed starting pattern})
\ll_x d_0+\frac{h}{d_0\log(2+h/d_0^2)}.
$$
In this formula $d_0\to0$ and $h<d_0/2$. It is uniform in the initial cutoff. In the larger shells $P\ge4/d_0$ use $\log(2+hP^2)\ge\log(2+h/d_0^2)$ and sum $2^j\exp(-c2^j\log\log(1/d_0))$. For the unrestricted $O(1/m)$ bound with $r-x\ge c/m$, start the dyadic shells at $m$ instead. There are finitely many shells up to $4m/c$, each with integer-count bound $O(1/m)$. Higher shells carry the extra Chernoff factor. This last argument does not require $r-x\to0$.

## Sum over the first added prime

Conditional on a pattern in the stated band, the first selected prime $a$ after $m$ lies in $(m,C_1m]$ or beyond $C_1m$. In the latter case, using the marked-shell estimate with $d_0=r-x\ge c/m$ gives total $O(1/(m(\log m)^2))$ for $C_1$ sufficiently large. If needed start the last collection at a dyadic cutoff; its constant can be chosen arbitrarily large. The probability of a fixed first prime $a$ is at most $1/a$. Conditional on this first prime, subsequent primes above $a$ are independent with their original laws.

The residual after adding $a$ is exactly
$$
d_a=r(1-1/a)-x = \frac{r(a-A)}{aA}.
$$
For $m<a\le C_1 m$, $A\asymp m$, and the separation bound lets us take $\eta$ so small that $|d_a|>2h$. When $d_a<0$ all further factors decrease the ratio, and a hit is impossible. Otherwise put $g=a-A\ge\rho$. Now $d_a\asymp g/m^2$. Applying the preceding tail estimate and summing over $a$ bounds the contribution by a constant times
$$
\frac1m\sum_{\substack{m<a\le C_1m\\a\ {\rm prime},\,a>A}}
\left(\frac{g}{m^2}+
\frac{1}{g\log(2+m/g)}\right).
$$
The first sum inside the parentheses is $O(1/\log m)$ by $\pi(C_1m)\ll m/\log m$. The terms with $\rho\le g<1$ contribute $O_\rho(1/\log m)$. For $2^k\le g<2^{k+1}$, Brun–Titchmarsh gives $O(1+2^k/(1+k))$ primes. With $L=\lfloor\log_2 m\rfloor$, the shells $0\le k\le L$ give at most
$$
O\!\left(\sum_{k=0}^L
  \frac{2^{-k}+(1+k)^{-1}}{1+L-k}\right)
=O\!\left(\frac{\log(2+L)}{1+L}\right).
$$
There are $O_{C_1}(1)$ more shells, each contributing $O(1/L)$. This proves the conditional estimate.

## Local law for the parents which do have a nearby prime

The same proof identifies their leading contribution for smooth test functions. Here set $h=m^{-2}$, write $\psi$ for a fixed compactly supported Lipschitz function on the real line, and take $\operatorname{supp}\psi\subset[-R_0,R_0]$ with $R_0\ge1$. Choose a fixed $K>2R_0$. For **every** pattern in the band $c/m\le r(d)-x\le C/m$,
$$
\mathbb E\!\left[\psi((X-x)/h)\mid C_{d,m}\right]
=\frac12\!\sum_{\substack{m<a\le C_1m,\ a\ {\rm prime}\\
                 |r(da)-x|\le Kh}}
  \frac1a\,\psi((r(da)-x)/h)+o(1/m),
$$
uniformly in the pattern. $C_1$ is a sufficiently large constant fixed above.

Indeed the possible first primes $a>C_1m$ have the high-shell bound already proved. Primes with $r(da)<x-Kh$ cannot hit the support of $\psi$. For $a\le C_1m$ with $r(da)>x+Kh$, the preceding two-deletion bound applies to their sum, with the window halfwidth $R_0h$ and $g$ bounded away from zero. This gives $O(\|\psi\|_\infty\log\log m/(m\log m))$. This step only needs separation for the terms retained in the far sum, regardless of the excluded near terms.

The remaining primes all have $a\asymp m$ and their number is $O_{x,c,C,K}(1)$ by the separation of the values $r(d)(1-1/a)$ for consecutive integers $a$. The probability of $a$ being the first selected prime is $a^{-1}\prod_{m<p<a}(1-1/p)=(1+o(1))/a$ uniformly in $a\le C_1m$. Conditional on this choice put $V_a=1-\prod_{p>a}(1-1/p)^{B_p}$. For each fixed $t>0$,
$$
 \mathbb P(V_a\le t/m^2)\longrightarrow \tfrac12
$$
uniformly for these $a$. For an upper bound, $V_a\ge1/p$ at any selected prime $p>a$, so the event forces absence of primes in $(a,m^2/(2t)]$. Its probability tends to $1/2$ by Mertens' product formula. For a lower bound require all primes from $a$ through $m^2\log m$ absent, which again has probability tending to $1/2$. The independent remaining tail has expectation $o(m^{-2})$ and Markov's inequality completes the bound. The asymptotic half is thus independent of $t$.

Conditional on a retained first prime, $X=r(da)(1-V_a)$. Set $z=(r(da)-x)/h$ with $|z|\le K$. With probability tending to $1/2$, the displacement $r(da)V_a/h$ is smaller than any fixed positive tolerance. The probability it lies between that tolerance and $2(K+R_0+1)$ tends to zero. Above this fixed bound the test function vanishes. Taking the tolerance to zero and using Lipschitz continuity proves that the conditional expectation is $\tfrac12\psi(z)+o(1)$ uniformly in $|z|\le K$. This proves the formula upon multiplying by the first-prime probability.

If $F$ has a finite derivative at $x$, the entire starting band's mass is $O(1/m)$. Averaging this uniform formula over all its patterns gives absolute remainder $o(m^{-2})$. The leading sum is explicit, over only one extra prime per term, with weight $\mathbb P(C_{d,m})/(2a)$.

## Specialization to an unattained rational

Let $x=u/b$ in lowest terms, and suppose it is not a finite totient ratio. For an upper parent $r(d)>x$, write $E=b\varphi(d)-ud$, a positive integer. For a new prime $a\nmid d$ the signed child defect is exactly
$$
 E'=b\varphi(da)-uda=E(a-A),\qquad A=b\varphi(d)/E.
$$
Any resonance with $|a-A|\le\kappa<1$ therefore contracts $|E|$ by a fixed factor. A chain starting from one fixed parent cannot continue making such transitions indefinitely while staying above $x$. The defects are nonzero integers.

For a parent $d\le Lm$ and a retained prime $a\le C_1m$, the scaled center satisfies
$$
 m^2 |r(da)-x|\ge\frac{m^2}{bda}\ge\frac{1}{bLC_1}.
$$
At a finite derivative the local law thus makes the total band contribution from $d\le Lm$ be $o(m^{-2})$ when the fixed test function has support in $(-1/(bLC_1),1/(bLC_1))$. Its uniform error can be averaged over this subfamily with the same mass bound. This is a statement about one finite band and fixed $L$. It does not exclude paths entering from larger denominators or prevent mass at successive scales from being supplied by different parents.

## What remains

The construction in the companion note has $A=p-1+o(1)$ for its own prefixes, so $\rho=1/2$ works along that sequence. The proposition above also holds for every other pattern satisfying the separation test at the same cutoff. A proof of the whole problem would still have to control patterns with $A$ close to a prime, prefixes with $r(d)-x$ outside the stated band, or an interaction between those alternatives at different scales. The present estimate places no bound of $o(h)$ on their combined mass.
