# Three prime divisors of n+1 when 3 does not divide n

**There is no positive integer $n$ with $2\varphi(n)=n+1$, $3\nmid n$ and exactly three distinct prime divisors of $n+1$.** Write those three primes as $2,r,s$ with $r<s$ odd primes. The following bounds reduce the problem to 26 explicit supports, with no bound on the exponents of $2,r,s$.

The equation implies $\gcd(n,2\varphi(n))=1$. Thus $n$ is odd and squarefree, since $p^2\mid n$ implies $p\mid\varphi(n)$. Every prime $p\mid n$ satisfies $p\ge5$, $p\notin\{r,s\}$ and $p-1=2^a r^b s^c$ for $a\ge1$, $b,c\ge0$. Since $\varphi(n)$ is even for $n>2$, we also have $n\ge4rs-1$. The target Euler ratio is

$$
\frac{\varphi(n)}n=\frac12+\frac1{2n}\le\frac12+\frac1{2(4rs-1)}.
$$

## Removing the large odd bases

If $p-1$ is a power of two and $p\ge5$ is prime, then $p=F_i=2^{2^i}+1$ for some $i\ge1$. Any finite selection of such factors contributes at least $3/4$ to the Euler product. Indeed the product over all $1\le i\le h$, including composite Fermat numbers, is $3\cdot2^{2^{h+1}-2}/(2^{2^{h+1}}-1)>3/4$.

For the remaining primes, replace $1/p$ by $1/(p-1)$ and sum over the entire grid with $b+c>0$. This bounds their reciprocal sum by $E=rs/((r-1)(s-1))-1$. The product inequality $\prod(1-u_i)\ge1-\sum u_i$ gives $\varphi(n)/n\ge(3/4)(1-E)$. For $r\ge7$ and $s\ge11$ this gives $43/80>154/307$, the largest possible target. For $r=5$ and $s\ge17$ it gives $129/256>170/339$. Both inequalities strengthen as either base increases.

For $r=3$ consider first $p=1+2^a3^b$. Trial division in the box $1\le a\le7$, $0\le b\le4$, gives the 18 primes at least 5 recorded in the transcript. The sum of reciprocals outside the box is at most $(3/2)2^{-7}+1/(2\cdot3^4)=371/20736$, by summing the two geometric strips. Multiplying the exact Euler product of the 18 primes by $1-371/20736$ gives a lower bound greater than $0.512$. Primes with $s\mid p-1$ contribute at most $3/(2(s-1))$ to the reciprocal sum, by another geometric series. Thus for $s\ge101$ the Euler ratio exceeds $(512/1000)(1-3/200)>606/1211$, the maximal target. The script checks the fractions.

## The finite support search

The remaining supports are $(r,s)=(3,s)$ for the 23 primes $5\le s<101$, together with $(5,7),(5,11),(5,13)$. The checker uses the grid and lattice routines from `ordinary-three-support-certificate.py`.

For each support enumerate $1\le a\le H$, $r^b,s^c<2^H$ and retain eligible $p=1+2^a r^b s^c$ up to $P<2^H$. Delete forbidden divisors $3,r,s$ and candidates proved composite by a proper trial factor or a failed Fermat congruence. Let $r^u,s^v$ be the first omitted powers. Summing three geometric strips bounds the reciprocal mass outside the box by

$$
\frac{rs}{(r-1)(s-1)}\left(2^{-H}+r^{-u}+s^{-v}\right).
$$

Add the reciprocal sum of surviving larger entries in the box to get the tail bound $E_{\rm tail}$. Round every contribution upward in units of $10^{-45}$. Starting with $1-E_{\rm tail}$, multiply the Euler factors of the remaining retained entries in reverse order, rounding each product downward. The resulting suffix bounds $L_j$ are lower bounds on the Euler ratio of every possible completion suffix, including the omitted tail.

At a node let $D$ be the product of selected entries and $A$ the corresponding product of $p-1$. Any completion has Euler ratio in $[(A/D)L_j,A/D]$. If $2A\le D$, it cannot attain the target. Before extending, the checker records $D$ whenever $2A=D+1$ and $rs\mid D+1$. For a larger completion, $n\ge M=\max(4rs-1,Dp_{\rm next})$, using $P+1$ after the last retained candidate. A branch closes if $(A/D)L_j>(M+1)/(2M)$.

Write $n+1=2^T r^b s^c$. A certified prime candidate $p$ divides $n$ exactly when $2^T r^b s^c=1\bmod p$. A verified primitive generator and three checked discrete logarithms express this as a linear congruence in $(T,b,c)$. Inclusion intersects the current exponent lattice with the congruence kernel. The checker reduces the congruence coefficients by integer changes of basis and checks the index after intersection. An excluded congruence cannot hold identically on an allowed lattice. Conversely, a candidate whose congruence is forced cannot be omitted. A candidate without a generator certificate retains both Euler branches.

The starting lattice is all of $\mathbb Z^3$. When $r=3$, the hypothesis $3\mid n+1$ already gives $3\nmid n$. When $r>3$, the nonzero residue $n+1\bmod3$ must differ from 1 because $3\nmid n$. In this case the checker initially forbids the linear congruence for $2^T r^b s^c=1\bmod3$. This search allows every positive exponent vector consistent with the hypotheses.

Run `python3 -I no-three-rank-three.py` in the worker archive, or with ordinary-three-support-certificate.py beside it. The transcript `no-three-rank-three-stdout.txt` records the grid parameters, candidate count, visited nodes, modular branch exclusions, recorded products and unresolved intervals for every support.

An independent implementation, `no-three-rank-three-independent.js`, uses one Fermat filter, downward rounding at scale $10^{40}$ and an independent discrete-logarithm and lattice calculation. Run `node no-three-rank-three-independent.js` to reproduce its companion transcript. The single Fermat filter retains some additional grid candidates. Both implementations close every support with zero completions and zero unresolved terminal intervals.

| Supports | $H$ | $P$ | Python nodes | Independent nodes |
|---|---:|---:|---:|---:|
| $(3,11)$ | 64 | $10^{16}$ | 471,814 | 473,576 |
| $(3,23)$ | 80 | $10^{20}$ | 1,368,073 | 3,723,372 |
| Other 24 supports combined | 16 | $10^4$ | 24 | 24 |
| **All 26** | | | **1,839,911** | **4,196,972** |
