# Kasami obstruction in every dimension divisible by 20

Scope: standard Kasami exponents K(k)=2^(2k)-2^k+1 only. The replay is finite evidence, not an official Lean checker receipt.

Let z have order 25 in GF(2^20). It exists since 25 divides 2^20-1. As z^5 is not 1, factorization of z^25-1 gives z^20+z^15+z^10+z^5+1=0. These two identities make a lemma proved in polynomial words independent of the chosen field model or particular primitive 25th root.

Write an integer word w for the sum of z^i over its set bits i. The order-25 model witness data below use b=32769=1+z^15, with b^16=b.

| exponent | x | x^16 | x^d | (x+1)^d |
|---:|---:|---:|---:|---:|
| 13 | 49730 | 51794 | 101905 | 69136 |
| 4033 | 41348 | 37256 | 169225 | 136456 |

In each row x^16 differs from x, while (x+1)^d+x^d=b. The relative Frobenius y↦y^16 has odd order 5. The five conjugates of x and the five conjugates of x+1 are distinct (the involution translation by 1 cannot occur inside a 5-cycle). Thus both derivatives have at least ten inputs. For the formal four-uniform exclusion it suffices to invoke the existing kernel-checked odd_relative_derivative_descent contrapositive.

If 20 divides n and raw K(k) is a unit exponent of differential uniformity four, previous arithmetic forces gcd(n,k)=2. Then k modulo 20 is 2,6,14,18. The corresponding residues K(k) modulo 1048575 are 13,4033,1032448,851968. The third is 2^8 times 4033 modulo 1048575, and the fourth is 2^16 times 13. Frobenius invariance and subfield monotonicity therefore preclude all four cases. This does not exclude every n=4 mod 8, or arbitrary non-Kasami exponents.

The pure Python replay does not depend on log tables; it checks the cyclotomic field polynomial, order, orbit size and all ten derivative witnesses by carryless multiplication. Separate direct word reduction supplied the data and found the test pairs. A Lean proof is being built from ordinary polynomial identities and the previously established odd descent.
