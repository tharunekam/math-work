# Exact supplier identities and the unresolved seventh level

Let $q=970157363036161$, and suppose the repeated odd prime bases of a unitary perfect number $n$ are exactly $53,q$. Write $a=v_2(n)$, $e=v_{53}(n)$ and $f=v_q(n)$, and assume $v_2(e)=23$. Let $P$ be the simple odd prime components. The checked certificate gives $128\mid f$. These identities apply in particular at the first remaining value $v_2(f)=7$.

The order of 2 modulo $q$ is $d=30317417594880$, with $v_2(d)=19$. The quotient $(53^{2^{23}}+1)/q$ is congruent to $260559091895703$ modulo $q$, and $(2^{d/2}+1)/q$ is congruent to $861274220551114$ modulo $q$. All displayed nonzero residues are checked using modular powers modulo $q^2$. The residue of $(2^{26}+1)/53$ modulo 53 is 35. The order of $q$ modulo 53 is 52. Thus $53\nmid q^f+1$ when $4\mid f$, as the exponent of a power equal to $-1$ would be 26 modulo 52.

Valuation of the exact unitary identity, and lifting at the odd primes 53 and $q$, give

$$
\begin{aligned}
f &=1+v_q(e)+{\bf1}_{a\equiv d/2\pmod d}(1+v_q(a)) + \sum_{p\in P}v_q(p+1),\\
e &={\bf1}_{a\equiv26\pmod{52}}(1+v_{53}(a)) + \sum_{p\in P}v_{53}(p+1),\\
a-1 &= \sum_{p\in P}v_2(p+1).
\end{aligned}
$$

The two indicator conditions on $a$ are disjoint, requiring $v_2(a)=18$ and 1 respectively. If $a\not\equiv d/2\pmod d$, then either $q^{127}\mid e$ or at least one simple prime $p$ is $-1$ modulo $q$. If $q\mid 2^a+1$, all $e$ copies of 53 must come from the simple components. For any positive required residual mass $g$ at an odd base $t$, at most $a-1$ simple components are available, so at least one $p$ satisfies $p+1\ge2t^{\lceil g/(a-1)\rceil}$.

Run `python supplier-ledger.py` for the modular residues. The earlier Lucas certificate in the two-base bundle covers the prime $q$ and the factors of $d$.

The odd factor $N=(q^{128}+1)/2$ has 1,919 decimal digits. Any odd prime divisor is $1$ modulo 256. A sieve of the progression $p=256h+1$ through $h=3,500,000,000$ found no prime divisor. Pollard $p-1$ with base 2 and bounds 200,000 and 2,000,000 found no factor. Williams $p+1$ with five parameters 3 through 7 and bounds 60,000 and 900,000 likewise found none. A two-stage Montgomery-curve ECM test completed 41 curves with bounds 1,750 and 100,000 and a further 28 with bounds 6,500 and 450,000, without a factor. The tests used the exact modular identity $q^{128}\equiv-1\pmod p$ for proposed primes. These finite searches leave $v_2(f)=7$ unresolved. The absence of a small or smooth factor gives no contradiction.
