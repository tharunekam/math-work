# Local solubility for every realizable defect pair

For $k\ge1$, let $P(n)=\prod_{i=1}^k(n+i)$ and $D(n)=P(n)/\operatorname{lcm}(n+1,\ldots,n+k)$. Choose any two actual defect values $d_1=D(n_0)$ and $d_2=D(m_0)$, and reduce $d_2/d_1=b/a$. At every prime $p$ the equation $aP(m)=bP(n)$ has a $p$-adic solution with precisely the specified local defect valuations and equal local LCM valuations. Consequently no combination of tests at a finite set of primes, including the exact defect values and congruence modulo arbitrarily prescribed powers, can by itself exclude that pair of defects at all integer heights.

To see this, choose an index $i$ attaining the maximum $e$ of the $p$-adic valuations of $n_0+t$. Since the interval contains a multiple of the largest power of $p$ at most $k$ (use $1$ if $p>k$), $p^{e+1}>k-1$. For $t\ne i$, put $w=v_p(t-i)\le e$. If $w<e$ then $v_p(n_0+t)=w$. If $w=e$ then $p^e\mid n_0+t$ and the maximality of $e$ forces equality. Thus
$$
 d_i^*=v_p(d_1)=\sum_{t\ne i}v_p(t-i).
$$
Likewise an index $j$ in the second starting block realizes the analogous $d_j^*=v_p(d_2)$. This is the endpoint-factorial observation also used in prior transport work.

Choose an arbitrarily large integer $E>\log_p k$. At $n=-i+p^E u$ with $u$ a $p$-adic unit, the LCM valuation is exactly $E$, the defect valuation is exactly $d_i^*$, and
$$
 P(n)=p^{E+d_i^*}T_i(u),\qquad
 T_i(U)=U\prod_{t\ne i}
 \left[(t-i)/p^{v_p(t-i)}+p^{E-v_p(t-i)}U\right].
$$
The reduction of $T_i(U)$ modulo $p$ is a nonzero constant times $U$. The same formula holds at $m=-j+p^E v$. Write $a',b'$ for the units obtained from $a,b$ by removing their $p$-parts. Since $d_2/d_1=b/a$,
$$
 v_p(a)+d_j^*=v_p(b)+d_i^*.
$$
Fix $u=1$ and solve $a'T_j(v)=b'T_i(1)$ in the units. Modulo $p$ this equation has one nonzero solution and its derivative is a unit. If $v_t$ is a solution modulo $p^t$, changing it to $v_t+sp^t$ changes the equation modulo $p^{t+1}$ by $sp^t a'T'_j(v_t)$. Exactly one $s\bmod p$ gives the next lift. This proves the local assertion without a global-solubility assumption.

For simultaneous integer representatives, include all primes $p\le k$ as well as the primes in the requested moduli. Retain sufficiently many residue digits at each prime to obtain all the desired congruences, with at least $E+1$ digits to preserve owner valuations. The Chinese remainder theorem then yields residue classes for $n,m$. Independently enlarging representatives makes $n\ge0$ and $m\ge n+k$ with arbitrary lower bounds. The defects equal $d_1,d_2$ exactly as ordinary integers, because defects cannot contain primes exceeding $k$: for any $p>k$ there is at most one divisible term. The construction achieves any prescribed finite precision; the resulting ordinary integer product equations need not be exact. Similarly it cannot constrain the archimedean slope to the extremely narrow range needed for an actual integral solution.

A finite modular sieve can still exclude individual residue classes within a fixed height search, and global arithmetic methods can combine local restrictions on auxiliary curves with a Mordell–Weil group. This argument identifies only the failure of independent local solubility to supply an integral contradiction for all starts.
