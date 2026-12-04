# Finite sets of obstructing primes for Sun's restricted four squares

For $n>0$ with $4\nmid n$, write
$$
 R(b,d)=n-4^a9^b-4^c25^d.
$$
A negative residual cannot yield an integer representation. A positive residual is a sum of two squares exactly when every prime $q\equiv3\pmod4$ has even valuation. This note isolates what a fixed, finite list of such primes can prove.

## Statement

Let $P$ be any finite set of primes congruent to 3 modulo 4. Suppose each $q\in P\setminus\{3\}$ satisfies at least one of
$$
 3^{q-1}\not\equiv1\pmod {q^2},\qquad
 5^{q-1}\not\equiv1\pmod {q^2}.
$$
For every $n>0$ with $4\nmid n$, choose $(a,c)$ according as $n\bmod4$ is 1, 2 or 3, taking respectively $(1,1),(0,1),(0,0)$. There are nonnegative $b,d$ for which $R\equiv1\pmod4$ and all valuations $v_q(R)$, $q\in P$, belong to $\{0,2\}$. This statement allows $R<0$. The congruence modulo 4 ensures $R\ne0$.

Put
$$
 T=\mathop{\rm lcm}\bigl(9,\{q^2(q-1):q\in P,\ q>3\}\bigr).
$$
One can take $2\leq b\leq T+1$ and $0\leq d\leq T-1$. In particular, for $n>4\cdot9^{T+1}+4\cdot25^{T-1}$ the residual can be chosen positive. The size estimate is intentionally loose.

## Proof

Each prescribed pair $(a,c)$ gives $R\equiv1\pmod4$, since $9^b,25^d\equiv1\pmod4$. Begin with $b=2$. If $3\in P$, the term $4^a9^b$ vanishes modulo 27 and $4^c25^d\equiv1\pmod3$. When $n\not\equiv1\pmod3$, any $d$ gives valuation zero at 3. Otherwise the desired congruence
$$
 4^c25^d\equiv n-9\pmod {27}
$$
has a solution. After dividing by $4^c$, its right-hand side is 1 modulo 3. The powers of 25 run through all nine classes $1+3j\pmod{27}$, because $25^3\equiv19\not\equiv1\pmod {27}$ and $25^9\equiv1\pmod {27}$. Thus $R\equiv9\pmod {27}$. Start the induction with exponent period $L=9$, keeping $b\geq2$ and $d\geq0$. Changing both exponents independently by multiples of $L$ preserves this local condition. The same initialization with $d=0$ works if $3\notin P$.

Process the remaining $q\in P$ in increasing order. By induction $L$ is the least common multiple of 9 and $r^2(r-1)$ for the primes $r>3$ already treated. Every prime divisor of $L$ is strictly smaller than $q$. If $q\nmid R$ leave the exponents as they are. If $q\mid R$, choose $g=9$ or $25$ with $v_q(g^{q-1}-1)=1$. The hypothesis supplies such a choice, since squaring $3^{q-1}$ or $5^{q-1}$, both 1 modulo $q$, leaves the valuation of the difference from 1 unchanged. Because $q\nmid L$, the binomial theorem gives
$$
 g^{(q-1)L}\equiv1+hq\pmod {q^3},\qquad q\nmid h .
$$
This element has order $q^2$ modulo $q^3$. Indeed its $q$-th power is $1+hq^2\pmod {q^3}$, and its $q^2$-th power is 1. Its powers therefore run through the $q^2$ classes that are 1 modulo $q$.

Let $W$ be the term with base $g$ and $V$ the other term. Neither is divisible by $q>3$, since also $q\ne5$. The desired multiplier $(n-V-q^2)/W\pmod {q^3}$ is 1 modulo $q$. Increase the exponent of $W$ by $j(q-1)L$ for a suitable $0\leq j<q^2$, leaving $V$ fixed. Then $n-V-W_{\rm new}\equiv q^2\pmod {q^3}$, so the valuation at $q$ is exactly 2, and all earlier tests are preserved.

Replace $L$ by $\mathop{\rm lcm}(L,q^2(q-1))$ in both cases. Euler's theorem implies that future exponent changes by multiples of this period preserve the residual modulo $q^3$. After completing the induction the period is $T$. Replace $b$ by its representative in $[2,T+1]$ and $d$ by its representative in $[0,T-1]$. All congruences survive and the claimed height bound follows.

## Consequences and limits

Any modulus $M$ all of whose prime divisors $q\equiv3\pmod4$ satisfy the hypothesis above or equal 3 admits a congruence solution to the original equation for every $n>0$. Here the exponents and the two free square roots are common integer choices for the entire modulus. To see this for $4\nmid n$, use the exponents obtained above. For odd $p\equiv1\pmod4$, let $i^2=-1\pmod{p^e}$. Every residue $z$ is a sum of squares because $((z+1)/2)^2+((z-1)/(2i))^2=z$. For $p\equiv3\pmod4$, every unit is a sum of squares modulo $p$ by intersection of the two subsets of size $(p+1)/2$ consisting of squares and of the target minus squares. At least one coordinate in the resulting pair is a unit, so one can correct that coordinate by a multiple of each successive power $p^k$ to lift the solution. Multiplying both coordinates by $p$ then covers valuation two. At 2, an odd residual congruent to 1 modulo 4 is either 1 or 5 modulo 8. Subtract 0 or 4 to obtain a number congruent to 1 modulo 8, which is a square modulo every power of 2. For the latter elementary assertion, an odd root modulo $2^k$, $k\ge3$, can be replaced by itself plus $2^{k-1}$ to toggle the next bit of its square. The Chinese remainder theorem combines the two coordinates separately. For general $n$, first divide out the maximal power $4^h$, then scale both roots by $2^h$ and increment each of $a,c$ by $h$.

The two independent enumerations alongside this note report that every $3<q\le10^8$, $q\equiv3\pmod4$, satisfies the displayed hypothesis. The exceptional lists for bases 3 and 5 are disjoint. This verifies a range of primes, not a numerical range of Sun's conjecture. It gives an unconditional impossibility result for any fixed congruence obstruction with these prime divisors, at any chosen precision.

A counterexample can still have a witness prime that depends on the chosen exponents. An exponent range bounded by $n$ may end before a congruence solution occurs. The positive-residual conclusion for fixed $P$ at large $n$ leaves arbitrary additional prime factors of that residual uncontrolled. No global representation or global counterexample follows.

Conversely, a proof by a fixed finite menu of exponent quadruples cannot suffice for every $n$, even if the desired class is $n\equiv7\pmod8$. For each distinct menu sum $S$, choose a distinct prime $q_S\equiv3\pmod4$ and impose $n\equiv S+q_S\pmod {q_S^2}$, together with $n\equiv7\pmod8$. CRT supplies arbitrarily large $n$ satisfying all conditions, and for these $n$ every menu residual has exactly one factor of its assigned prime. The needed bad prime set grows with the menu. Infinitely many primes 3 modulo 4 are available by the elementary argument using $4\prod q_S-1$.

## Reproduction

```sh
python prime_check.py 100000000
g++ -std=c++17 -O3 -Wall -Wextra -pedantic verify_prime_check.cpp -o verify_prime_check
./verify_prime_check
```

The Python check uses a full Eratosthenes sieve and direct exponentiation modulo $q^2$. The C++ check uses a segmented sieve after trial-division generation of its small primes. It examines the half power in base-$q$ digit pairs to test whether its value is either sign of 1 modulo $q^2$. Intermediate products stay below $3\cdot10^{16}$, inside the unsigned 64-bit range. Their raw results are in the adjacent text files.
