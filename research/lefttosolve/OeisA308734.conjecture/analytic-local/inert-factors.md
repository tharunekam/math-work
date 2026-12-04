# Inert-prime densities for the actual smooth offsets

Fix nonnegative $a,c$, write $u=4^a$, $v=4^c$, and put $S(b,d)=u9^b+v25^d$. These are the two restricted squares in Sun’s problem. Each statement applies in particular to the three possible $(u,v)$ for $n\equiv7\pmod8$. We average $b,d$ independently in long initial intervals, keeping the same two exponents at all primes. For a fixed modulus this gives the periodic average, with zero-density initial transients discarded at 3.

For $q\equiv3\pmod4$ and $e\ge1$, let $W_{q,e}(t)$ be $q^{-e}$ times the number of ordered pairs $x,y$ modulo $q^e$ whose squared norm equals $t$. Its average over $t$ is 1. If $j=v_q(t)<e$, then $W_{q,e}(t)$ is $1+1/q$ for even $j$ and zero for odd $j$. On the zero class its value is 1 for even $e$ and $1/q$ for odd $e$. Indeed a nonzero target modulo $q$ has $q+1$ preimages. This follows by taking the norm from the cyclic group $\mathbb F_{q^2}^\times$, writing its elements as $x+iy$ with $i^2=-1$. Each nonzero solution has $q$ lifts to any specified lift of the target at the next precision, by changing one unit coordinate. A norm divisible by $q$ requires both roots divisible by $q$. Dividing out a common power and counting the free upper digits gives the stated formula. For the zero class both roots are multiples of $q^{\lceil e/2\rceil}$.

## Exact one-prime answers

At $q=3$, the first summand vanishes modulo $3^e$ for $b\ge\lceil e/2\rceil$. As $d$ varies, $v25^d$ visits every class congruent to 1 modulo 3 equally often. Indeed $v_3(25-1)=1$, and successive cubing increases this valuation by one, giving order $3^{e-1}$ modulo $3^e$. Uniformly averaging a norm over lifts of a target modulo 3 recovers its normalized count at 3, by projecting the two roots. Thus for **every** $e\ge1$ the averaged factor is $4/3$ if $n\not\equiv1\pmod3$ and $1/3$ otherwise.

For $q>3$ inert, put
$$
 h=\mathrm{ord}_q(9),\quad k=\mathrm{ord}_q(25),\quad
 s=\min\{v_q(9^h-1),v_q(25^k-1)\}.
$$
For $f=\min(e,s)$ the exact marginal factor is
$$
 K_{q,e}(n)=\frac1{hk}\sum_{i<h,\ j<k}W_{q,f}(n-u9^i-v25^j).
$$
Indices start at zero throughout. To prove this, fix $b\equiv i\pmod h$, $d\equiv j\pmod k$. If $w=v_q(9^h-1)$, the powers of $9^h$ run through the entire principal unit group $1+q^w\mathbb Z/q^e$ for $e>w$. The binomial expansion gives $v_q((9^h)^{q^t}-1)=w+t$, which supplies the full group order. The same argument applies to 25. Multiplication by the fixed unit in each coordinate turns its additive distribution into the uniform measure on the corresponding residue class. The sum is therefore uniform among lifts of $u9^i+v25^j$ modulo $q^f$. Averaging $W_{q,e}$ over these lifts gives $W_{q,f}$ by projection of $(x,y)$. This includes simultaneous exceptional lifting at both bases and proves stabilization for $e\ge s$.

When $s=1$, write $m_q(n)=\#\{(i,j):u9^i+v25^j\equiv n\pmod q\}$. Then
$$
 K_q(n)=1+1/q-m_q(n)/(hk).
$$
There is at most one matching $j$ for each $i$ and conversely. At every inert $q>3$, including $s>1$, set $L=1+1/q-K_{q,e}$. Then
$$
 0\le L\le(1+1/q)\frac{m_q(n)}{hk}
 \le\frac{1+1/q}{\max(h,k)},\qquad \mathbb E_{n\bmod q^e} L=1/q .
$$
If $q\mid n$, then $m_q(n)=0$ because both terms are nonzero squares and $-1$ is a nonsquare. The factor is $1+1/q$. These bounds hold for all $a,c$.

## The actual common-exponent average

Let $P$ be a finite set of inert primes with precisions $e_q$. The normalized joint density averages $\prod_{q\in P}W_{q,e_q}(n-S(b,d))$ over the **same** $b,d$. There is an exact finite formula even when the prime-to-$q$ orders overlap. Put $H=\mathrm{lcm}_{q\in P,\ q>3}(h_q,k_q)$, with empty lcm 1. Average over $i,j\pmod H$. For each $q>3$ the factor in this inside product is
$$
 W_{q,f_q}(n-u9^i-v25^j),\qquad
 f_q=\min(e_q,s_q+v_q(H)).
$$
For $q=3$ use $W_{3,f_3}(n-v25^j)$ with $f_3=\min(e_3,1+v_3(H))$. The average of the products is the required density. In fact write $b=i+HB,d=j+HD$. At $q>3$ the two lifting depths for this progression are $v_q(9^{h_q}-1)+v_q(H)$ and $v_q(25^{k_q}-1)+v_q(H)$. At 3 only the second coordinate survives. Above these depths the local computations require only $q$-power digits of $B,D$. The Chinese remainder theorem makes these digits independent across the primes after $i,j$ are fixed. In particular, all precisions stabilize at the indicated finite thresholds where the minimum stops growing.

For $n=31$, $u=v=1$, and modulus $63$, the marginal product differs from the joint count. Modulo 9 only $d\equiv2\pmod3$ has nonzero normalized norm count, equal to 1. Modulo 7 the two cycles are $1,2,4$ and $1,4,2$. Exactly two of the nine index pairs sum to $31\bmod7$. Conditional on $d\equiv2$, one in three values of $b$ hits. Thus the marginal product is $(1/3)(8/7-2/9)=58/189$, whereas the joint factor is $(1/3)(8/7-1/3)=17/63$. Both values persist at all higher powers of 3 and 7 by the joint formula, since $H=3$. This example uses an actual primitive input and an admissible offset family.

For a finite $P$ with $s_q=1$ at every $q>3$, the stabilized joint density is at least $\prod_{q\in P}1/q$ for every $n$. Process the primes in increasing order. All earlier norm weights at any finite precision depend only on residue classes of $b,d$ with periods having prime divisors smaller than the current $q$. Condition on these classes and also on $b,d$ modulo $h_q,k_q$. The periods conditioned on are still prime to $q$. The current factor after averaging its remaining $q$-power digits takes one of $1+1/q,1/q$ on each such class, while earlier factors are constant. This gives the lower bound inductively. At 3 its minimum is $1/3$. The bound decreases with $P$; primes with simultaneous exceptional lifting retain the exact finite formula above.

The companion moment estimate treats all inert primes without an ordinary-lifting assumption. None of these local counts imposes the Archimedean bound $S(b,d)\le n$ or establishes the global equation for each input.
