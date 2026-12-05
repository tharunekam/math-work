# Free squarefree cyclotomic parts with odd support

Let \(n\) be even and unitary perfect. Write \(a=v_2(n)=2^t m\), with \(m\) odd. For every squarefree divisor \(d>1\) of \(m\) with an odd number of prime factors, the cyclotomic part is free **if and only if** \(t=1,\ d=3\), and 7 and 13 each divide \(n\) exactly once. The entire free part in this case is \(\{7,13\}\), as occurs for 87360.

An ordinary prime divides \(n\) exactly once. The part at \(d\) starts with ordinary divisors of the associated cyclotomic factor and includes their ordinary descendants through the odd factors of \(p+1\). Freeness means that neither the initial factor nor any descendant numerator uses a repeated odd prime. Every ordinary prime has a unique supplier. These facts and the charge bounds below use the [divisor-budget argument](GENERAL-DIVISOR-BUDGET.md). Graham established the classical Mersenne-path method and the squarefree odd-part classification used in that argument. [Graham, 1989](https://www.fq.math.ca/Scanned/27-4/graham.pdf)

## Bounds for a free part

For \(t=0\), every \(d>1\) is already charged by the divisor-budget theorem. Suppose \(t\ge1\). Put \(L=2^t,\ X=2^L,\ u=1/X\). Cancellation in the free forest \(V\) gives \(W(V)=1/H\), where
\[
 W(S)=\prod_{p\in S}(1+1/p),\qquad
 H=\frac{\Phi_{2d}(X)}{X^{\varphi(d)}}=(1+u)^{-1}
       \prod_{\substack{c\mid d\\c>1}}(1+u^c)^{\mu(d/c)}.
\]
The first \(c>1\) is the least prime factor \(\ell\), with positive sign. Its logarithm exceeds the absolute sum of all later terms, since \(\log(1+u^\ell)\ge u^\ell/(1+u^\ell)>u^{\ell+2}/(1-u^2)\). Hence \(W(V)<1+1/X\) and every vertex exceeds \(X\). The established least leaf is \(2X-1\). [Second-terminal gap](SECOND-TERMINAL-GAP.md)

Use \(g(S)=X(1-1/W(S))\). In particular \(g(V)=X(1-H)\). The whole positive logarithmic tail is at most \(\epsilon=u^3/(1-u^2)\), whence \(H\le[(1+u)(1-\epsilon)]^{-1}\). This implies
\[
 g(V)\ge 1-\frac{X}{X^2-1}.
\]
Indeed \((1+u)(1-\epsilon)(1-u+u^2/(1-u^2))-1
=u^4(1-u-u^2)/[(1-u)^2(1+u)]>0\). At \(X=4\) the preceding upper bound on \(H\) gives \(g(V)\ge44/59\). If also \(3\nmid d\), use the smaller logarithmic tail bound \(4^{-5}/(1-4^{-2})=1/960\) to get \(g(V)\ge4[1-(4/5)/(1-1/960)]\).

Partition the forest into upwards paths starting at the leaves. The first designated leaf can receive its entire ancestor chain; subsequent paths may stop below their actual root. Every prime in \(V\) is \(1\bmod3\), since 3 is absent and \(p\equiv2\bmod3\) would supply it. A path successor of \(c\) is therefore \(kc-1\) with \(k\) even and \(k\equiv2\bmod3\). If the next vertex is at least \(kc-1\), the weight of the whole remaining path is \(<kc/(kc-2)\), including when the path stops. This follows by telescoping on the lower bounds \(1+(kc-2)2^i\) for successive vertices. A path from terminal \(2^v-1\) has \(g<X2^{1-v}\). Its exponent \(v\) is an odd prime here. For disjoint paths or unions,
\[
 g(S\cup T)=g(S)+(1-g(S)/X)g(T)\le g(S)+g(T).
\]

## Large \(X\)

In fact in any free odd-support part with even \(L\) and \(X\ge32\), \(4X-3\) is forced. If absent, the next multiplier from \(c=2X-1\) is at least 8: the double is absent, \(4c-1=8X-5\) is divisible by 3, and 6 uses 3. The main path then has \(W<(2X/c)\cdot4c/(4c-1)=8X/(8X-5)\), hence \(g<5/8\). All other terminal exponents are at least \(L+3\), so their total contribution is \(<1/3\). This gives \(g(V)<23/24<1-X/(X^2-1)\).

For squarefree \(d\), primality of the least terminal requires \(L+1=2^t+1\) prime, so \(t\) is a power of two. Any surviving \(t\ge3\) is divisible by 4. Hence \(L\equiv6\bmod10,\ X\equiv9\bmod11\) and the compulsory \(4X-3\) has proper factor 11. This excludes every \(t\ge3\).

## The paths from 31 and 127

Suppose an ordinary path cannot use a multiplier having an odd prime divisor below 16. The following caps apply even when that path ends early.

* Starting at 31 gives \(1-1/W<101/2048\). With no 61, the next multiplier is at least 8, so \(W<128/123\). With 61, the first two vertices have weight \(64/61\). The next vertex is 487 or its multiplier is at least 16, since 121 and 243 are composite. Without 487 the weight is \(<512/487\). With 487 the prefix weight is \(512/487\), and its next multiplier is at least 8 since \(973=7\cdot139,\ 1947=3\cdot649\). Thus \(W<2048/1947\).
* Starting at 127 gives \(1-1/W<9/1024\). The next multiplier is at least 16 since 253, 507 and 1015 are composite. Thus \(W<(128/127)(8\cdot127)/(8\cdot127-1)=1024/1015\).
* Exponents 9 and 11 are unavailable: the former is composite, and \(2^{11}-1=23\cdot89\). For all exponents at least 13 the sum of \(1-1/W\) is \(<\sum_{v\ge13,\ v\ \mathrm{odd}}2^{1-v}=1/3072\).

At \(t=2\), \(X=16\) and all ordinary vertices exceed 16. The least terminal is 31. The three caps yield \(g(V)<101/128+9/64+1/192=359/384<239/255\), contrary to the lower bound.

## The case \(t=1\)

Now \(X=4\). The prime 5 is unavailable in \(V\), since it is either repeated or the ordinary root of \(C_1=5\). Choose the path from 7 to include every ancestor of 7.

If 13 is absent, the next multiplier above 7 is at least 32. Among even values \(2\bmod3\) below 32, multiplier 2 gives absent 13, 8 gives 55, 14 supplies 7 twice, 20 uses 5, and 26 uses 13. The resulting cap is \(g<17/32\). A disjoint path cannot use any odd prime factor below 16 in a multiplier. Indeed 3, 5, 11 and 13 are absent, and the unique supplier of 7, if ordinary, is already on 7's path. The bounds for 31, 127 and the larger terminals give combined \(g<359/1536\) on these other paths. The product identity, increasing in both arguments on this interval, yields
\[
 g(V)<17/32+(1-17/128)\,359/1536<44/59.
\]
Therefore 13 occurs. It must be directly above 7, since \(13+1=2\cdot7\). Their weight is \(16/13\); \(W(V)<5/4\) now forces each other ordinary vertex to exceed 64.

If \(3\mid d\), the factor \(C_3=\Phi_6(4)=13\) supplies 13, so disjointness forces \(d=3\). Suppose \(3\nmid d\). With 103 absent, the next multiplier above 13 is at least 32: 2 gives 25, 8 gives absent 103, 14 would supply 7 a second time, 20 uses 5, and 26 repeats 13. The main path has \(g<49/64\). The other terminals start at 127 or exponent at least 13. A multiplier below 16 from 127 cannot use 7 since 13 already supplies 7; the remaining potential small odd cofactors are unavailable. The previous 127 cap and exponent tail give a combined \(g<7/192\). Thus
\[
 g(V)<49/64+(1-49/256)\,7/192<4[1-(4/5)/(1-1/960)].
\]
This forces 103. Its numerator \(104=8\cdot13\) puts it directly above 13. The prefix has weight \(128/103\); a separate 127 is impossible because \((128/103)(128/127)>5/4\). Multipliers below 8 above 103 are excluded by 205 and 411 being composite or by the factor 3. The main-path bound is \(g<101/128\), and other paths contribute less than \(1/768\). Once more \(101/128+1/768<4[1-(4/5)/(1-1/960)]\).

The only case left is \(t=1,d=3\). Its root is 13 and the only odd descendant is 7; both being ordinary is sufficient as well as necessary. [Free 3-power classification](PRIME-POWER-ROOTS.md)

## Lower bounds for repeated-prime charge

Let \(R\) be the sum of the exponents of the repeated odd primes of \(n\). For \(m>1\), write \(m=\prod_i q_i^{e_i},\ k=\omega(m)\). The number of even-support divisors, including 1, is
\[
 E=\tfrac12\bigl(\tau(m)+\prod_i(1-e_i)\bigr).
\]
For \(t\ge1\), at most one even-support part can be free: every nontrivial free even-support part must contain 3, while a free \(d=1\) is the path \(5,3\) at \(t=1\). [Even-support bound](EXTERNAL-PRIME-POWERS.md) · [Graham descent](GENERAL-DIVISOR-BUDGET.md)

Put \(\eta=1\) exactly when \(t=1,\ 3\mid m\), and 7 and 13 are ordinary; otherwise let \(\eta=0\). The theorem shows that at least \(2^{k-1}-\eta\) squarefree odd-support indices are charged. The sum of all charges is at most \(R\), so
\[
 R\ge E+2^{k-1}-1-\eta\ge 2^k-1-\eta .
\]
The second inequality follows by counting squarefree divisors of even support. In particular \(4\mid v_2(n)\) implies \(R\ge2^{\omega(m)}-1\). When even-support free parts are independently excluded, both lower bounds increase by one. For \(t=0\) the prior bound \(R\ge\tau(m)-1\) applies.

The adjacent Python verifier replays the rational inequalities, local multiplier exclusions and the five specified known unitary perfect numbers. It finds the free index \(d=3\) for both 87360 and 146361946186458562560000. The exact upper bounds in the last three \(X=4\) comparisons are \(48099/65536,\ 13027/16384,\ 607/768\); the applicable lower bounds are \(44/59\) and \(764/959\). These are arithmetic and written proof checks. This classification has no Lean kernel receipt.
