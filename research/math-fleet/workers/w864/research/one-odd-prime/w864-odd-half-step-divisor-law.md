# The odd multipliers in the W864 factor equation

Let ℓ be prime. Up to exchanging x and y, the complete list of positive odd x,y satisfying

    (1+8ℓx)(1+8ℓy)=(16ℓ)^4+1

is (ℓ,x,y)=(2,1,3855).

## Divisor law

Let k=2^s m be even with m odd and positive. If d is any positive divisor of k^4+1, then d≡1 (mod 8) and the Jacobi symbol satisfies

    (d/m) = (−1)^((d−1)/8).

Indeed, take any prime p|d. The order of k modulo p is 8, so p≡1 (mod 8) and Euler's criterion gives

    (k/p) = (k^4)^((p−1)/8) = (−1)^((p−1)/8).

The supplementary law gives (2/p)=1. Consequently (m/p)=(k/p). For positive a,b≡1 (mod 8), the identity

    (ab−1)/8 = (a−1)/8 + (b−1)/8 + 8((a−1)/8)((b−1)/8)

shows that the sign on the right is multiplicative. Taking the product over the prime factors of d with their multiplicities gives (m/d)=(−1)^((d−1)/8). The two odd integers m,d are coprime, and d≡1 (mod 4). Quadratic reciprocity for Jacobi symbols therefore yields (d/m)=(m/d). The convention for m=1 also gives the displayed law.

In particular, if d is a square modulo m then d≡1 (mod 16). This holds whenever d≡1 (mod m). For odd ℓ let k=16ℓ and take d=1+8ℓx. Then d≡1 (mod ℓ), whereas odd x and odd ℓ give d≡9 (mod 16). This excludes every odd ℓ, including ℓ=3.

For ℓ=2, the right side is 32^4+1=1,048,577=17·61,681. The number 61,681 is prime by trial division through 248. Both factors are 1 modulo 16 with odd multipliers 1 and 3,855. Independently, sorting x≤y gives x<64 because (1+16·64)^2>32^4+1, and testing every odd x between 1 and 63 gives exactly x=1. The accompanying standard-library checker verifies both arguments.

## Consequence for Euler’s totient

Let ℓ be an odd prime and put N=(16ℓ)^4+1. If ℓ divides φ(N), some prime divisor p of N satisfies p≡1 (mod ℓ), since ℓ does not divide N. The divisor law gives p≡1 (mod 16), hence p≡1 (mod 16ℓ). When N is composite, p and N/p form two proper factors congruent to 1 modulo 16ℓ. Any previously established obstruction to such an ordinary factor pair now applies directly.

Assume the previously established Vieta bound ℓ^7≤k^4 for that split. For k=16ℓ it implies ℓ^3≤65,536, hence ℓ≤40. For every odd prime ℓ>40 with composite N we now have gcd(ℓ,φ(N))=1. Every unit's order is then coprime to ℓ, so a^(N−1)≡1 is equivalent to a^65536≡1 for every integer base a. Congruence to 1 under either positive exponent makes a a unit.

The checker factors each N in the remaining finite interval by exact trial division and calculates its unit-group exponent λ(N). It compares gcd(λ(N),N−1) and gcd(λ(N),65536). Among primes ℓ≤40, values N for ℓ=3,5,17 are prime. The unique *composite* exception to equivalence for every base is ℓ=7, where

    N = 157351937 = 3361·46817,     λ(N) = 702240,
    gcd(λ(N),N−1) = 224,           gcd(λ(N),65536) = 32.

A separating base is a=287. Its two respective residues modulo N are 1 and 88511200. Base 3 gives respective residues 51235792 and 56309227 and fails both congruences. At ℓ=2 the two order bounds coincide. Therefore for base 3 the equivalence holds for every prime ℓ with composite N, including 7.

For a mixed-factor check of the sign, 44^4+1=41·113·809 has m=11. Its divisor 41·809=33169 is 1 modulo 16 and has Jacobi symbol +1 modulo 11; its divisor 41·113=4633 is 9 modulo 16 and has Jacobi symbol −1 modulo 11. The proof includes repeated prime factors by multiplicativity.
