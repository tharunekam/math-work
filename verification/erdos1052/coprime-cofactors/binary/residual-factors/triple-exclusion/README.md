# Exclusion of two divisors of the odd half-exponent

Let n be unitary perfect and write $v_2(n)=2m$ with m odd. If **at most one odd prime** divides n to exponent greater than one, then

$$7971\nmid m \qquad\text{and}\qquad 11283\nmid m.$$

Equivalently, if 3 divides m, neither 2657 nor 3761 divides m. This applies to every choice of a possible repeated odd prime, including the case with none. The proof needs no assumption about 13, the size of n, or the exponent of 53. The cases in which 3 does not divide m remain open.

The following table records the complete set of odd primes where each contradiction could fail. For either value of p its two rows are disjoint, so an n with at most one repeated odd prime cannot avoid both contradictions.

| p | Binary seed | Necessary location of a repeated odd prime |
|---:|---:|---|
| 2657 | 159421 | 5, 79, 1009, 159421 |
| 2657 | 235734677622601 | 3, 17, 235734677622601 |
| 3761 | 781505713 | 11, 12539, 781505713 |
| 3761 | 91211773, together with 5 | 3, 5, 44537, 45605887, 91211773 |

## Why the witnesses work

The unitary divisor-sum equation is $\prod_{r\mid n,\ r\text{ prime}}(r^{v_r(n)}+1)=2n$. An odd prime dividing a component therefore divides n. If an odd prime q divides n simply, its own component is q+1. If an odd prime r divides two different components, or its square divides one component, then its square divides n.

Suppose $3p\mid m$. The quotient $m/(3p)$ is odd, so $4^{3p}+1$ divides $4^m+1$, the binary component. For each seed q in the table, the replay verifies $4^{3p}\equiv-1\pmod q$. The same holds for 5 because 3p is odd.

* **2657, first witness.** The successor of 159421 is $2\cdot79\cdot1009$. If the seed, 79 and 1009 are simple in n, the two distinct components $79+1=80$ and $1009+1=1010$ both supply 5. Hence 5 is repeated.
* **2657, second witness.** The successor of 235734677622601 is divisible by 17. If the seed and 17 are simple in n, $17+1=18$ supplies $3^2$. Hence 3 is repeated.
* **3761, first witness.** The successor of 781505713 is $2\cdot11\cdot2833\cdot12539$. If the seed and 12539 are simple in n, the two components $781505713+1$ and $12539+1=12540$ both supply 11. Hence 11 is repeated.
* **3761, second witness.** The successor of 91211773 is $2\cdot45605887$, and $45605887+1=2^{10}\cdot44537$. If these three primes and 5 are simple in n, $44537+1$ and $5+1$ both supply 3. Hence 3 is repeated.

If 53 is specifically the only repeated odd prime, the smaller 2657 seed and the shorter 3761 witness already suffice. For 2657 one can also use the single branch through 79, since both $79+1$ and the binary component supply 5. For 3761 the seed 781505713 directly supplies 11, after which $11+1$ and $5+1$ both supply 3.

## Replay and minimality

Run either command from this directory. Both use their language's standard library and read the adjacent certificate file.

```sh
node verify.js
python3 verify.py
```

The certificates form a recursive Lucas primality proof for 33 primes including the base prime 2. Each row supplies a complete prime factorization of q−1 and a base g satisfying $g^{q-1}=1\pmod q$ and $\gcd(g^{(q-1)/r}-1,q)=1$ for every prime r dividing q−1. For any prime divisor h of q these tests force the order of g modulo h to be q−1, so h ≥ q and q is prime. The replay also checks every successor, square and two-supplier witness, and the disjointness of both pairs of exception sets. Factor leads from FactorDB are independently checked by the certificate and modular exponentiation.

The least prime divisor of $4^{3p}+1$ other than 5 and 13 is **159421** for p = 2657 and **91211773** for p = 3761. Indeed the order of 2 modulo such a divisor must be one of 4, 12, 4p or 12p, since $2^{6p}=-1$ modulo that prime. Orders 4 and 12 give only 5 and 13. The replay thus tests every integer $1+4ph$ starting at h = 1. There are 15 tests through 159421 for 2657, and 51,948 through 781505713 for 3761. The latter search finds precisely 91211773 and 781505713. The larger seed has the shorter contradiction.
