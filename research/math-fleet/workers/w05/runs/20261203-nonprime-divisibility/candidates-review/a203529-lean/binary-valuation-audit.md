# Second verification of the binary valuation bound

I found no gap in the all-$n$ claim for the prime $2$. The same author wrote the original argument and this review. The finite verification below uses a separately implemented calculation of both actual valuations at every cutoff. The registered root also quantifies implicitly over every odd prime through its divisibility condition; that part remains unresolved.

The reviewed manuscript has SHA-256 `f0741dae7fa276b1bd83c3704a6f093e85185a2b6c9433a0aa99d0245fc889f9`. The original finite checker has SHA-256 `f627a3110ed46f2da8c191deefff38c81cbaeefa1a73bbc980996b9a4ed1be74`.

**Removal accounting.** In a row of the full interval indexed by $j$, the factors with smaller partner range from $j+1$ to $2j-1$. Legendre's formula gives the row valuation $j-2+s(j)-s(j-1)$, including zero for $j=1$. Summation gives the stated full-interval valuation. For a removed prime $t$ the full product from $t+1$ through $t+X$ includes $2t$ once. Subtracting its valuation gives the stated incident-row formula. A pair of removed vertices is subtracted twice and must be restored once. The $P-1$ odd primes give at least $\binom{P-1}{2}$ upon restoration. The only other removed prime is $2$, of valuation one. Expanding with $n=X-P$ gives the displayed lower bound in the manuscript, including its constant $+2$. The singleton $X=1$ is handled separately.

**Tail constants.** The proposed wheel bound follows from $\varphi(210)=48$ with four exceptional primes, and $1/4-48/210=3/140$. Thus the final wheel inequality already holds for integer $X\ge2427$. The shortfall from one half of a complete count in bit position $i$ is at most $2^{i-1}$ for any incomplete period. Summation yields the lower bound $S(n)\ge n(h-1)/2$ with $h=\lfloor\log_2 n\rfloor$. Since $n\ge3X/4$ in the stated tail, $h\ge b-1$. The remaining coefficient is $3(b-2)/8-1-(b+1)/4=b/8-2$, which is zero at the first permitted value $b=16$ and positive thereafter.

**Endpoints and second computation.** The original finite script sieves exactly $0$ through $65{,}535$, excludes $0$, includes $1$, and increments $S(n)$ using the preceding number of nonprimes. Its exact and lower-bound branches meet at cutoffs $64$ and $65$; the uniform tail begins at $65{,}536$.

The second checker classifies each cutoff by trial division. For each new nonprime $x$ and each $q=2,4,\ldots,65536$, it adds the number of earlier nonprimes in residue $-x\bmod q$ to the numerator valuation. It adds $\lfloor m/q\rfloor$ to the denominator valuation, where $m$ is the number of earlier nonprimes. These powers cover every possible factor of every pair sum through the endpoint. This calculation uses neither the analytic lower bound nor binary digit sums.

| Cutoff $X$ | Distinct nonprimes $n$ | Numerator valuation | Denominator valuation | Gap |
|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 0 | 0 |
| 64 | 46 | 1,117 | 916 | 201 |
| 65 | 47 | 1,148 | 958 | 190 |
| 65,535 | 58,993 | 1,761,373,570 | 1,739,597,584 | 21,775,986 |

All 58,993 nonprime cutoffs passed; the minimum gap was zero. The second checker's SHA-256 is `caa56a315b09bbaccfc2b09a1af0637bb0f23b5ceb456faa376b9f6c26037de0`. [Second checker](binary_audit_check.py)
