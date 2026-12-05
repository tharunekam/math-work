# Prime witnesses with a unique ordered pair of Fibonacci indices

Write U(s,t)=F_s+F_t². Take s,t≥2 with at least one odd Fibonacci number and odd primes p. Write H(n) for the number of ordered triples (p,s,t) with p+U(s,t)=n and P(n) for the number of distinct primes in these triples. Both functions are zero on an empty set of representations.

## Two complete arithmetic progressions

The identity H(n)=P(n) holds for every nonnegative integer in either progression.

| n modulo M | M | Fixed admissible shift | First prime in the fixed-shift progression |
| ---: | ---: | --- | ---: |
| 4,217,622,774 | 5,193,801,690 | U(2,3)=5 | 30,186,631,219 |
| 62,072,857,311 | 78,265,218,570 | U(2,7)=170 | 62,072,857,141 |

On each progression infinitely many n have a representation from its fixed shift, by Dirichlet's theorem. The identity constrains the multiplicity of each fixed prime. Different primes may represent the same n.

Use the unbounded classification from EXACT.md (source revision 681511bdf83e0f4f845acdee080c40326decf285). The small doubled shifts are 9,14,17,22,30,59. For t≥6 all the others are A_t=F_(2t−1)+F_t² and B_t=F_(2t−3)+F_t². A_t is even exactly for t≡1 mod 3. B_t enters the admissible list only for t≡1 mod 3 and is then even. Each listed shift occurs twice and the listed values are all different.

In the even input progression each relevant odd duplicate shift d has d≡n modulo at least one of 3,5,7,11,31,41,61. In the odd input progression each relevant even d has d≡n modulo at least one of 3,5,7,11,23,31,41,61. The exact verification of each divisibility statement uses period 240 in t. Here are the actual residue assignments in the order given.

| Input parity | Residues modulo the listed base primes | Extra condition |
| --- | --- | --- |
| Even | 0,4,1,2,17,6,58 | n≡2 mod 29 |
| Odd | 0,1,3,3,2,26,22,47 | n≡1 mod 19 |

An odd prime n−d would have to equal one of the listed base primes q. In the first progression n−d never equals q modulo 29, and in the second n−d never equals q modulo 19. The Fibonacci pair periods for these guard primes are 14 and 18. Checking t modulo 42 and 18 respectively incorporates the mod-3 index condition. This rules out equality with q, even at the bottom of the progressions. Relevant small doubled shifts pass the same tests individually. A doubled shift of the other parity cannot leave an odd prime. The finite verification is exhaustive because the Fibonacci recurrence determines each later pair from its predecessor. Finally the displayed fixed shift d has gcd(n−d,M)=1, giving infinitely many represented inputs by the prime number theorem in arithmetic progressions or Dirichlet's theorem.

## Exact mean correction on any fixed arithmetic progression

Let C(n)=H(n)−P(n). Let M≥1 be fixed, r arbitrary, and T=lcm(3,π_F(M)), where π_F is the period of the Fibonacci state modulo M (period 1 for M=1). Let a be the number of residues t mod T with gcd(r−A_t,M)=1 and b the number of residues t mod T with t≡1 mod 3 and gcd(r−B_t,M)=1. Evaluate a modular sequence using any sufficiently large positive lift of the residue t. Let φ=(1+√5)/2 and let ϕ(M) be Euler's totient. Then

    lim_{X→∞} (M/X) Σ_{n≤X, n≡r (mod M)} C(n) = M(a+b)/(2T ϕ(M) log φ).

Indeed C(n) counts each doubled shift d once when n−d is an odd prime. Each of the finitely many small d contributes O_M(X/log X) terms to the unnormalized sum. For the two exponential families, Binet's formula gives log d=2t log φ+O(1). Each residue class t mod T in either eligible family therefore supplies (log X)/(2T log φ)+O(1) shifts d≤X. If gcd(r−d,M)>1, any prime counted must divide M, giving O_M(log X) total across the nonunit classes. For the unit classes, the prime number theorem in each of the finitely many reduced residue classes gives (1+o(1))X/(ϕ(M) log X) as a uniform upper bound per shift. For any fixed 0<ε<1, retaining d≤X^(1−ε) gives the same uniform asymptotic per retained shift, since X−d=X(1+o(1)). The count of retained indices is (1−ε) times the leading logarithmic count. Multiply by M/X, take limits and let ε tend to zero. Discarding the prime 2 has no effect on the limit. When a+b=0 the upper bound from the small and nonunit classes already tends to zero after normalization.

As examples the full sequence and either single parity class have mean correction 2/(3 log φ). The two finer progressions above have C(n)=0 pointwise, including at the finite exceptions. These identities concern representations that exist and leave the unrestricted existence problem open.

## Replay

Run `python3 verify_unique_prime_pairs.py` with Python 3.9 or later. The verifier generates the Fibonacci residue orbits, checks the cover and guard, checks primality of all modulus factors by trial division, checks the seed offsets, and finds the first fixed-shift example in each progression. This independent Python replay and the original JavaScript search agree. Native Python exit 0:

```text
r=4217622774 m=5193801690 T=240 base_histogram={1: 114, 2: 49} guard=29 guard_T=42 seed=(2,3) example_n=30186631224 example_p=30186631219
r=62072857311 m=78265218570 T=240 base_histogram={1: 113, 2: 24, 3: 26} guard=19 guard_T=18 seed=(2,7) example_n=62072857311 example_p=62072857141
```
