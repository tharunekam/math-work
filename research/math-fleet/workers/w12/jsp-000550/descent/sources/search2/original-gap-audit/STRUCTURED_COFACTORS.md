# Two large divisors on disjoint intervals

Let $I=[n+1,n+k]$ and $J=[m+1,m+k]$ be intervals of positive integers, where $k>0$ and $m\ge n+k$. Write $M(I),M(J)$ for their LCMs.

**Uniform bound.** For every $\eta>0$ there is $m_0(\eta)$ such that $m\ge m_0(\eta)$ and $M(J)\mid M(I)$ imply $k<m^{1/2+\eta}$. In particular, every counterexample to the original equality conjecture obeys this restriction. The dependence on $\eta$ is asymptotic.

## Determinant certificate

Take two numbers $B_s\in J$ and two positive divisors $q_s\mid B_s$ with $s=1,2$. Suppose each $q_s$ divides some $A_s\in I$. This follows from one-way LCM divisibility whenever each $q_s$ is a prime power. The integer $B_1A_2-B_2A_1$ is divisible by $q_1q_2$, because row $s$ of the determinant is divisible by $q_s$. Coprimality of the two $q_s$ is unnecessary. On the other hand,
$$
 |B_1A_2-B_2A_1|
 \le B_1 |A_2-A_1|+ A_1|B_1-B_2|
 \le (k-1)(m+n+2k).
$$
If the product of the two divisors exceeds this bound the determinant vanishes. Writing $B_s=q_s a_s, A_s=q_s b_s$, both ratios $a_s/b_s$ are the same reduced fraction $u/v>1$, since every later number exceeds every earlier one. Thus $u\ge2$ divides both $a_s$. In particular,
$$
 \gcd(B_1/q_1,B_2/q_2)=1,\quad q_1q_2>(k-1)(m+n+2k)
 \quad\Longrightarrow\quad M(J)\nmid M(I)
$$
when both divisors are prime powers.

## Two applications of the published short-interval sieve

Jia and Liu's positivity of their equation (3) gives an exactly prescribed factorization in a short interval. The parameter and page references are in `PRIMARY_INPUTS.md`. Fix two distinct admissible constants $0<\epsilon_1<\epsilon_2<\min(\eta,1/100)$, by choosing two sufficiently large distinct integers $K_s>4$ and setting $\epsilon_s=4/[13(K_s-4)]$. Apply their result twice at $x=m$. For sufficiently large $m$, there are integers
$$
  m<B_s=q_s a_s\le m+m^{1/2+\epsilon_s},
  \qquad q_s>2^{-K_s}m^{25/26-\epsilon_s/2},
$$
where $q_s$ is prime and every prime divisor of $a_s$ belongs to $\left(m^{\epsilon_s/8},2m^{\epsilon_s/8}\right]$. The displayed bands are disjoint for large $m$, since their endpoint ratio tends to infinity. This makes $a_1,a_2$ coprime.

To finish, assume $M(J)\mid M(I)$. There is no prime in $J$, as such a prime would be greater than every earlier entry. The short-interval prime theorem of Baker, Harman and Pintz implies $k<2m^{0.525}$ for all sufficiently large $m$. For the formulation giving a prime in $[z-z^{0.525},z]$, put $z=m+2m^{0.525}$; its lower endpoint is strictly larger than $m$ for large $m$. If also $k\ge m^{1/2+\eta}$, both $B_s$ belong to $J$. Their prime product is $\gg_{\epsilon_1,\epsilon_2}m^{25/13-(\epsilon_1+\epsilon_2)/2}$; this exponent exceeds $1.9$. The determinant bound is at most $4mk<8m^{1.525}$ since $k\le m$. The certificate contradicts $M(J)\mid M(I)$.

This argument uses the complete cofactor constraint in Jia and Liu's sieve sum, beyond their headline lower bound on the largest prime factor. No conclusion about all $k\le\sqrt m$ follows.

* C. Jia and M.-C. Liu, *On the largest prime factor of integers*, Acta Arithmetica 95 (2000), 17–48. https://doi.org/10.4064/aa-95-1-17-48
* R. C. Baker, G. Harman and J. Pintz, *The difference between consecutive primes, II*, Proc. London Math. Soc. 83 (2001), 532–562. https://doi.org/10.1112/plms/83.3.532
