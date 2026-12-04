# Finite-target Catalan screening at one Fibonacci index

Let an odd target progression be specified by a residue R mod M, with 2|M. Fix an even Fibonacci value F_s and 1 <= t <= T with C_t even and C_t+F_s+3 <= R. For an odd prime p|M, the only Catalan residue it screens at this Fibonacci index is a_p=R-F_s mod p. When p>2T, p divides no eligible C_t, since C_t divides (2t)!. Consequently a large prime with a_p=0 screens none of these finite rows, although for a fixed p its zero residue is attained by most Catalan numbers as the index grows.

## Occupancy of a nonzero residue

For p>=5 and a nonzero residue a mod p, let K count indices in 1 <= t <= T with C_t=a mod p. For 1 <= H < p/2,
```
K <= 1 + T/(H+1) + (floor(T/p)+1)H(H+1)/2.
```
Indeed, if C_t and C_{t+h} both equal a mod p, the exact integer identity obtained by multiplying the Catalan recurrence gives a root of
```
P_h(x) = product_{i=0}^{h-1}(4x+4i+2) - product_{i=0}^{h-1}(x+i+2).
```
The identity uses no modular division. The polynomial has degree at most h and is nonzero modulo p: at x=-2 its second product vanishes, while its first could vanish only for i=(p+3)/2 mod p, outside 0 <= i < h. Thus at most (floor(T/p)+1)h starting indices produce a collision at gap h. Of the consecutive gaps in the increasing list of matches, at most T/(H+1) exceed H. Summing over the remaining gaps proves the bound. For p>2T choose H near T^(1/3) to obtain K=O(T^(2/3)), uniformly in p and a.

A deterministic spacing bound applies when p is larger. For t>=1, every factor in the first product is larger than the matching factor in the second product. Thus 0<P_h(t)<(4T+2)^h when t+h<=T. If p divides P_h(t), then h>log(p)/log(4T+2). This yields K <= 1+T log(4T+2)/log(p). A prime with log(p) of order T screens at most O(log T) such rows.

For each p with a_p!=0 also bound K by E_p(T), the number of t<=T such that p does not divide C_t. Summing the best of these bounds over distinct prime divisors gives an upper bound on the number of screened rows. If every p|gcd(R-F_s,M_odd) exceeds 2T, the zero residues contribute nothing. A family with small-prime exception sum o(T) and o(T^(1/3)) remaining primes of size >2T cannot screen a positive proportion of the O(T) rows at this index. This statement assumes exactly those estimates; a height bound alone does not imply them.

## Published five-shift progression

For the least target in certificate 547e5d36a8a418f02be53b8f493fd8f07619c25c, s=1986 gives T=52181. The exact fixed-target verifier is bf5b9189a8d46f6cb83564c21f758ddd0441830c. It gives gcd(R-F_1986,M_odd)=1242282047003136549992531013121, coprime even to 200000!. Of 52166 parity-eligible rows, 42251 have gcd(R-F_1986-C_t,M)=1. This is a count of unscreened residuals, not a primality determination. Individual residuals may still be composite. A prime-divisor subwheel inheriting the same residues cannot remove these 42251 cells by a congruence from the original wheel.

The height of assigning one private new divisor to each of these rows is at least the product of the first 42251 integers greater than one, namely 42252!. This is a lower bound on the resulting modulus, not on the least positive representative of its residue class.

The two-row gap recurrence argument is elementary. Garaev, Luca and Shparlinski study other distribution estimates for Catalan numbers and central binomial coefficients: https://researchers.mq.edu.au/en/publications/catalan-and-ap%C3%A9ry-numbers-in-residue-classes/.
