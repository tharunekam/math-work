# Consequences for all multiples of degrees 34 and 38

Write M_n=2^n−1 and let S_n be the set of unit residues inducing differential uniformity four in GF(2^n). For even n, every unit exponent acts as identity or squaring on GF(4), so its derivative at difference one takes output one on all four subfield elements. For even k dividing n, a six-input obstruction in GF(2^k) remains a six-input obstruction in GF(2^n). Consequently reduction modulo M_k maps S_n into S_k.

All unit Frobenius orbits at degree n have size n, since the order of 2 modulo 2^n−1 is exactly n and a unit can be cancelled. Reduction from the full group of units modulo M_n to the units modulo M_k is onto when k divides n. Indeed one may lift any unit while avoiding the finitely many extra prime divisors by CRT; each fiber then has the same size. This gives the explicit inequalities

- 34 dividing n implies n·a(n)/φ(M_n) ≤ 33/336849900 = 11/112283300.
- 38 dividing n implies n·a(n)/φ(M_n) ≤ 37/4822382628.

When 646 divides n, both restrictions apply. Their densities multiply despite the common factor of the moduli. The identity gcd(2^34−1,2^38−1)=2^2−1=3 implies the generalized CRT identifies units modulo their least common multiple with the fiber product of the two unit groups over the units modulo 3. Multiplication by 2 pairs the two nonzero mod-3 classes in each full unit group and in each allowed set S_k: allowed sets are unions of Frobenius orbits. Thus exactly half of each allowed set lies over each class. The number of compatible allowed pairs is |S_34|·|S_38|/2, and the size of the full fiber product is φ(M_34)·φ(M_38)/2. Reduction from U(M_n) onto that fiber product has equal-size fibers. Therefore

    n·a(n)/φ(M_n) ≤ (11/112283300)·(37/4822382628) < 7.52 × 10^−16

for every positive multiple of 646. This is an ordinary arithmetic consequence of the two finite exhaustions. It gives an upper bound on the fraction of units passing the two subfield tests. It does not prove the conjectured exact count for n=646 or its multiples.
