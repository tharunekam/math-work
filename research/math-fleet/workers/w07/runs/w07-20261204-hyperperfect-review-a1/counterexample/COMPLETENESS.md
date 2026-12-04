# Exact enumeration for a fixed odd k and a fixed number of distinct primes

Consider $k\sigma(n)=(k+1)n+k-1$ with odd $k>1$ and $n>1$.
All integer bounds in `complete.py` follow from the equation.

## Necessary arithmetic conditions

A prime $n$ cannot satisfy the equation. For a composite $n$ with least prime factor $p$, its distinct proper divisors $1,n/p$ give $n-1=k(\sigma(n)-n-1)\ge kn/p$. Thus $p>k$, and in particular $n$ is odd. The original equation gives $n\equiv1\pmod k$ and $\sigma(n)\equiv2\pmod4$. Multiplicativity shows that precisely one prime has odd exponent. That prime $q\equiv1\pmod4$ has exponent $1\bmod4$. Writing $n=q b^2$ then shows $q$ must be a unit square modulo $k$. Also $\gcd(n,\sigma(n))\mid k-1$, so $\gcd(n,\sigma(n))=1$.

If $a$ is a proper unitary divisor of a solution, then $k\sigma(a)<(k+1)a$. Indeed, writing $n=ab$ with $b>1$ coprime to $a$ gives $k\sigma(a)(b+1)\le (k+1)ab+k-1$. The opposite inequality $k\sigma(a)\ge(k+1)a$ would make the left side exceed the right side.

## Recursive bounds

The assigned prime powers have product $a$. The set $P$ contains distinct identified primes whose exponents remain free. Each also carries a minimum possible power. A further $t$ unidentified primes must exceed every previously identified prime. Put

$$
K=k\sigma(a),\quad L=(k+1)a,\quad V=\prod_{p\in P}p,\quad W=\prod_{p\in P}(p-1),\quad g=KV-LW.
$$

When a further prime or exponent remains, $L>K$ is necessary by the proper-unitary-divisor inequality. If $P$ is nonempty, its largest $p$ divides $KV$ and does not divide $LW$. It exceeds $k+1$, divides neither $a$ nor any $p_i-1$, so $g\ne0$. If $P$ is empty, $g=K-L<0$.

Write $x_p=p^{e_p}, X=\prod x_p$, and $F=\prod(1-1/(p x_p))$. The exact abundancy of the powers indexed by $P$ is $VF/W$.

* If $g<0$ and $t=0$, their supremum is too small.
* If $g<0$ and $t>0$, the least fresh prime $s$ satisfies $LW(1-1/s)^t<KV$. Bernoulli's inequality gives $s<tLW/(-g)$. The code chooses each successive prime in increasing order.
* If $g>0$ and $t>0$, $aX$ is a proper unitary divisor. Therefore $g<KV(1-F)\le K\sum_{p\in P}(V/p)/\min x_p$.
* If $g>0$ and $t=0$, the equation is $KVF=LW+(k-1)W/X$, so $g\min x_p\le K\sum_{p\in P}(V/p)+(k-1)W$.

In either positive case, at least one unresolved power has an explicit finite bound. Branch over the smallest such power $x$, and require every other already identified unresolved power to exceed $x$. Distinct prime powers with different primes cannot tie. This lower bound need not hold for a prime identified only later. Each step identifies a new prime or fixes an exponent. The integer $2t+|P|$ strictly decreases, giving termination for every fixed input.

For a final known prime $p$, the equality is simply $g p^e=K+(k-1)(p-1)$. For a final unknown prime $q$ and empty $P$, reduction of the equation modulo $q$ gives $q\mid K-k+1$. Writing $D=L-K>0$, the inequalities $1+1/q\le\sigma(q^e)/q^e<q/(q-1)$ further give $K-k+1\le Dq<L$. The resulting interval contains at most $k+1$ candidates. Divisibility and certified primality checks suffice.

## Efficient last-prime interval

When $t=1, P\ne\varnothing, D=LW-KV>0$, the last prime $q$ obeys

$$
q\le Q=\left\lfloor\frac{LW-1}{D}\right\rfloor.
$$

Choose

$$
Y=\left\lceil\frac{K\sum_{p\in P}(V/p)(Q+1)+W(k-1)}{D}\right\rceil .
$$

Enumerate every branch where a smallest current power is at most $Y$. On the remaining branch every $x_p>Y$, hence $X>Y$ and $1-F\le\sum_p1/(px_p)<\sum_p(1/p)/Y$. The full equation is

$$
KVF\frac{\sigma(q^f)}{q^f}=LW+\frac{(k-1)W}{Xq^f}.
$$

Since $\sigma(q^f)/q^f\ge1+1/q$, this gives

$$
Dq>KV-\frac{K\sum_p(V/p)(q+1)+W(k-1)}{Y}\ge KV-D.
$$

Together with $Dq<LW=KV+D$, this leaves at most two consecutive integers for $q$, independent of $Q$. The code certifies prime candidates using trial division or Lucas's criterion with fully factored $q-1$ and verified prime factors. A found solution also triggers independent recomputation of the divisor-sum factors using sums of powers.

The results cover only individual completed pairs of $k$ and distinct-prime count. They do not settle the conjecture for unbounded $k$ or unbounded support.
