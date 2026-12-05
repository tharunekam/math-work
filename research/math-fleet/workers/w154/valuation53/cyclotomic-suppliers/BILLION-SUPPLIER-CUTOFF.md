# A billion-scale obstruction for an uncharged repeated level

Let n be even and unitary perfect, v₂(n)=2m with m odd, and let R be the sum of the full exponents of all repeated odd primes in n. If Ω(m)>R+1, then
```
v₂(n) ≥ 2·10^18,                  largest odd prime factor of n > 2^2,000,000,000.
```
The integer n also has two Mersenne prime factors with twin-prime exponents, each exceeding two billion. This numerical result is independent of a Mersenne catalogue. It follows from the graph argument and a directly replayable table of 7,465 proper factors.

As shown in [the repeated-prime argument](GENERAL-REPEATED-PRIMES.md), an uncharged repeated level then has s=q^k, q≥11 prime, q≡29 modulo 30, k positive and odd, and q^(k+1)|m. Put X=4^s. The same argument forces the ordinary primes 2X−1, 4X−3 and 8X−1. The exponents 2s+1 and 2s+3 are prime. The [extension through degree twelve](TWELFTH-SUPPLIER.md) forces in particular every
```
p_d = 2^d X − (2^(d−2)−1),        3 ≤ d ≤ 10.
```
These claims apply to the selected uncharged component even if more than one odd prime of the ambient integer is repeated. Within that component all roots and children are ordinary, every odd child is in the same part and exceeds X, and the local modulo-3 condition and the exact product gap are identical to the unique-53 case. The proof of the extension uses only these local conditions. No repeated prime can occur in an internal numerator.

## The residue 1259 modulo 1260

There are 42 residues congruent to 29 modulo 30 in [0,1260). The possible divisors 7,17,29,37,113 eliminate every one except 1259. To check a residue r and one such divisor p, either p divides 1260 and one of the two required prime exponents, or 4^1260≡1 modulo p and one of the ten required prime forms vanishes at X≡4^r modulo p. The accompanying verifier checks these conditions, including properness. For instance when s is 5 or 11 modulo 18, X is respectively 25 or 21 modulo 37. The former makes p₁₀ divisible by 37, and the latter makes p₄ divisible by 37.

The power of 2 in the residue has a general explanation. Write b=v₂(s+1)≥1 and F=2^(2^(b+1))+1. Then 4^(s+1)≡−1 modulo F, since 2(s+1)=2^(b+1) times an odd number. Consequently p_d≡1−2^(d−1) modulo F. In particular F divides p_d whenever d>1 and 2^(b+2) divides d−1; F is a proper divisor because d≥2^(b+2)+1 and p_d>2^(d−1). An uncharged level cannot contain the complete chain through the first such d. For b=1 this already rules out p₉, so the forced ninth vertex implies 4|s+1. Since k is odd, it implies q≡59 modulo 60.

## The finite certificate

Put T=10⁹. For k=1, the progression q≡1259 modulo 1260, q<T, contains exactly 7,355 prime bases for which 2q+1 and 2q+3 are prime. For odd k≥3 and q^(k+1)<T², additionally imposing s≡1259 modulo 1260 leaves 109 pairs with k=3 and one with k=9. Here the higher-power enumeration does not prefilter by the primality of 2s+1 or 2s+3.

Each row of `billion-supplier-factors.tsv` supplies an integer strictly between one and a compulsory target which divides that target. Forms 0 and 1 are 2X−1 and 4X−3; forms 2 through 9 are p₃ through p₁₀; forms 10 and 11 are 2s+1 and 2s+3. The largest witness in this file is 6,323,773. The table SHA-256 is fea9a4df0ec1dde81953ce200f7f9c3a206096168ea9e1be6184b78670be5d60.

The original enumeration sieved the three linear progressions together and generated modular factors of the ten forced prime forms. A second implementation uses Fermat rejections, then unconditional trial division by every possible prime divisor up to the square root, then arbitrary-precision modular powering of each claimed factor. Reproduce it with `python3 verify_billion_supplier_factors.py` beside the table. It reports 7,465 verified proper divisors. This is sufficient for both bounds: if s<T, then q≤s and q*s<T²; all such candidates have been excluded. Hence s≥T and m≥q*s≥T². The compulsory ordinary prime 4X−3 exceeds 2^(2T). In fact s≥1,000,000,259 by its residue.

These are necessary conditions on the binary exponent and the prime divisors of a hypothetical exceptional number. The graph theorem is awaiting formalization, and this calculation does not settle the registered upper-bound conjecture.
