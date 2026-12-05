# Many prime summands close to the represented input

Write $L=\lfloor\log_2 X\rfloor$. For each positive integer $q$ with $L\ge26000q+1$, the result gives at least $X/(320L)$ different integers $300<n\le X$. Each selected $n$ admits more than $L/(4000000q^2)$ distinct odd prime summands $p$ with

$$
(n-p)^q\le n,\qquad n=p+F_s+F_t^2,\qquad s,t>L/(202q).
$$

In every representation above, both indices exceed one and $F_s$ is odd. For fixed $\varepsilon>0$, taking $q\ge1/\varepsilon$ gives at least a constant times $\log X$ different prime summands within $n^\varepsilon$ of each selected $n$. The constant can depend on $\varepsilon$. The counting lower bound concerns selected inputs in a prefix. The registered conjecture quantifies over every individual input above 300.

## Counting the witnesses

Put $m=L-1$ and $Y=2^m$. First use $q$ as the exponent bounding the deficit against $X$. Set $N=\lfloor(\lfloor m/q\rfloor-44)/42\rfloor$. The Fibonacci grid supplies $N^2$ distinct values $v=F_s+F_t^2$. Its rows have $s\equiv1\pmod3$, hence $F_s$ is odd. Both indices exceed $N$. The largest shift is at most $2^{42N+44}$, so $v^q\le Y$.

The elementary binomial bound supplies $P$ distinct odd primes at most $Y$ with $Y\le5mP$. Adding each prime to each shift yields $N^2P$ incidences among the $2Y+1$ possible sums from zero through $2Y$. A fixed sum has at most $N^2$ incidences because each shift determines the prime. Its incident primes are distinct because each prime also determines the shift.

The numerical inequality
$$
(2Y+1)\lfloor N/(6000q)\rfloor+\lfloor P/4\rfloor N^2<N^2P
$$
implies that more than $P/4$ sums each have degree above $\lfloor N/(6000q)\rfloor$. Removing the smallest positions leaves enough sums to give $X\le320L|S|$ for the retained set $S$. It also gives $X\le320L(n+1)$ for every $n\in S$. The bounds $2Y\le X<4Y$ transfer the construction to every eligible prefix endpoint.

## Measuring the deficit against the input

Apply that construction with exponent $2q$. For $L\ge64$, induction gives $2^L\ge1048576L^2$. The inequalities $2^L\le X\le320L(n+1)$ force $640L\le n$ and then $X\le n^2$. Consequently $(n-p)^{2q}\le X\le n^2$ implies $(n-p)^q\le n$. Substituting $2q$ gives the constants in the statement.

## Formal evidence

EveryRelativePrimes.lean proves the population and witness bounds under the Fibonacci laws and the elementary prime supply. The sixteen-module receipt verified-relative-core.json records the exact native Lean commands, their exit status, axiom reports and product hashes. The canonical laws and prime supply also appear in the successful companion specialization in verified-prefix.json. ExactRelativePrimes.lean supplies the stock Nat.fib, Nat.Prime and Odd specialization for the relative result. The canonical absolute and relative deficit theorems both passed the pinned kernel. The twenty-one-module receipt verified-canonical-near-primes.json contains the full output, source hashes and 105 product hashes. An independent [hosted build](https://github.com/tharunekam/math-work/actions/runs/47543009091) is also tracked.
