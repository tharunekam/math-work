# Reciprocal tail of the ordinary prime divisors

Let $n$ be unitary perfect, let $53$ be its only repeated odd prime, and suppose $13\mid n$ and $v_2(n)=2m$ with $m$ odd. Put $O=\{q:q\text{ is prime},\ q\mid n,\ q\notin\{2,3,5,7,13,53\}\}$. For each such $n$, its ordinary primes satisfy

| Threshold $Y$ | Strict upper bound for $S_n(Y)=\sum_{q\in O,\ q>Y}1/q$ |
| ---: | ---: |
| $10^{12}$ | $2.837794031\times10^{-11}$ |
| $10^{15}$ | $3.823995378\times10^{-14}$ |

In particular their contribution to $\sigma^*(n)/n$ above either cutoff is at most $1/(1-S_n(Y))$. Indeed the elementary symmetric sum of degree $j$ in the numbers $1/q$ is at most $S_n(Y)^j$. The estimate applies separately to each possible $n$ and requires no factorization of either binary residual component.

## Partition into chains

The unitary perfection equation is $\prod_{p^a\parallel n}(p^a+1)=2n$. Each odd prime other than $53$ divides this product at most once. Since $m$ is odd, $5$ divides $4^m+1$. The component $5+1$ supplies $3$, and $13+1$ supplies $7$. These facts reserve the unique occurrences of $3,5,7$. Their three prime factors together with $13$ are simple in $n$, and their four abundance factors multiply to $128/65$. Every $q\in O$ therefore satisfies $1+1/q<65/64$, so $q>64$. No $q\in O$ is $2$ modulo $3$, since then $q+1$ would supply a second occurrence of $3$. Thus $q\equiv1\pmod3$.

Every odd prime divisor $r\ne53$ of $q+1$ divides $n$. It belongs to $O\cup\{13\}$ by the three reserved occurrences. If there is such a divisor, choose one and draw the edge $q\to r$. Stop at $13$ and at every $q$ with no such divisor. Each vertex has at most one outgoing edge by construction. Each has at most one incoming edge because its exponent in $2n$ is one. Each edge decreases strictly, since $q+1\ge2r$ and $r>2$. The finite graph on $O\cup\{13\}$ is a disjoint union of chains.

The possible terminal vertices are contained in

$$T=\{13\}\cup\{t>64:t\text{ prime},\ t+1=2^a53^b,\ a\ge1,\ b\ge0,\ a+b\text{ odd}\}.$$

The parity follows from $t+1\equiv2\pmod3$ and $2\equiv53\equiv-1\pmod3$. Read a chain upward from its terminal. Each next vertex $q$ satisfies $q-1\ge2(r-1)$ for its child $r$. If the first vertex above an integer $Y\ge13$ is $u$, the sum of reciprocals from that point up is less than or equal to $2/(u-1)$. If the terminal $t\le Y$, this is at most $2/Y$. If $t>Y$, it is at most $2/(t-1)$. Distinct chains have distinct terminals, giving

$$S_n(Y)\le\frac{2\,\#\{t\in T:t\le Y\}}Y+2\sum_{t\in T,\ t>Y}\frac1{t-1}.$$

Counting exponent pairs gives $\#\{t\in T:t\le Y\}=O((\log Y)^2)$. The geometric estimate below with cutoff $Y+1$ bounds the remaining sum by $O((\log Y)/Y)$. In particular $S_n(Y)=O((\log Y)^2/Y)$ uniformly in $n$.

## Finite verification and infinite remainder

Set $W=10^{50}$ and enumerate $w=2^a53^b\le W$ with $a+b$ odd and $w-1>64$. There are 1,236 such weights. Keep $t=w-1$ whenever $c^{t-1}\equiv1\pmod t$ for $c=2,3,5,7,11$. Every prime under consideration passes all five tests by Fermat's little theorem. Retaining composites that pass only increases the bounds. Include $13$ separately. This gives 14 small terminal candidates at $10^{12}$ and 19 at $10^{15}$.

There are $h=29$ rows $b$ with $2\cdot53^b\le W$. In each such row the sum of $1/w$ over $w>W$ is less than $2/W$ by doubling, even when all parities are allowed. For the subsequent rows let $b_0=h$. Their total is $53^{-b_0}(53/52)<(2/W)(53/52)<4/W$. For $w>W$, $1/(w-2)\le (W/(W-2))/w$. Hence $2(h+2)/(W-2)$ bounds the entire omitted sum of $1/(t-1)$ before the factor of two in the chain inequality.

Run `node verify.mjs` from this directory. The verifier uses standard ECMAScript integer arithmetic and rounds every reciprocal upward in units of $10^{-80}$. Its JSON output reproduces [receipt.json](receipt.json), including the candidate lists below each threshold, the bounded mass of the larger candidates, and the contribution from beyond $W$.
