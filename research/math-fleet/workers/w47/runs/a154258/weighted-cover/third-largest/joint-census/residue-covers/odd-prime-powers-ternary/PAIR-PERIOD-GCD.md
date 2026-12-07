# Full Fibonacci pair period divisors

Write $G_t=\gcd(F_t,F_{t+1}-1)$ with $F_0=0$ and $F_1=1$. A positive integer $r$ divides $G_t$ precisely when the standard Fibonacci matrix to the power $t$ is the identity modulo $r$, using $F_{t-1}=F_{t+1}-F_t$. For odd $t$, taking determinants gives $-1\equiv1\pmod r$. Hence $G_t$ divides 2, and equals 2 precisely at the odd multiples of 3 by the Fibonacci period modulo 2.

For $t=2n$, write $a=F_n$, $b=F_{n+1}$, $c=F_{n-1}$, and $L_n=b+c$. The doubling formulas give $F_{2n}=aL_n$ and $F_{2n+1}=a^2+b^2$. For even $n$, Cassini gives $bc-a^2=1$, hence $F_{2n+1}-1=a(2a+b)=aL_{n+1}$. Consecutive Lucas numbers are coprime by the recurrence and $\gcd(L_0,L_1)=1$. Thus $G_{2n}=F_n$ for even $n$. For odd $n$, Cassini gives $bc-a^2=-1$, hence $F_{2n+1}-1=bL_n$. Consecutive Fibonacci numbers are coprime, so $G_{2n}=L_n$ for odd $n$. Index zero separately gives $G_0=0$.

The fast implementation computes one Fibonacci pair at the half index. The direct definition is independently replayed at every index from 0 through 2,048.
