# A growing bank for the reverse exclusion

For all sufficiently large X the number E(X) of primes p≤X, p≡1 modulo 5, such that there is no pair of positive integers s,d with d | sp+1 and 5s | p+d satisfies

    E(X) ≤ X exp(−(log log X)²/500).

All logarithms are natural. This is an upper bound for the reverse exclusion alone. It also bounds the corresponding subset of the registered 25-mask progression. The threshold for X is not made effective here. The proof below tracks the dependence on the number of fixed divisors, which is essential because that number now increases with X.

## Classes and subgroups

Write t=log log X, k=floor(t/100), D={5j−1:1≤j≤k} and L=lcm(5,D). Work above sqrt(X), so every retained prime is coprime to L for large X. Fix its reduced class a modulo L and fix, at every d in D, the stabilizer H_d of the divisor residues of (p+d)/5. As shown in [the finite stabilizer argument](reverse-divisor-stabilizers.md), i_d=[(Z/dZ)^×:H_d]≥2 and at most i_d−2 prime factors, counted with multiplicity, of this cofactor lie outside H_d. The total allowance is at most K=3k² since the sum of d−2 is (5k²−k)/2. Put κ=1+Σ(1−1/i_d)≥1+k/2.

There are at most 5(5k)^k input classes. In a group of order at most 5k, every subgroup has a generating set of size at most log₂(5k), since adjoining an element outside the current subgroup at least doubles its size. Hence all subgroup and input choices together cost at most exp(O(k(log k)²)). This logarithmic cost is o(t²).

## Uniform sieve product

Let Y=exp(k⁴) and z=X^(1/(20k²)). Eventually Y<z. For every prime Y<q≤z take forbidden residue zero, together with −d modulo q for each d whose unit class q modulo d lies outside H_d. These residues are different and the nonzero ones are units, since q>5k. Let ν(q) be their number. Thus 1≤ν(q)≤k+1.

Uniformly in all strata, partial summation of the Siegel–Walfisz theorem gives

    Σ_{Y<q≤z} ν(q)/q
      = κ(log log z−log log Y) + O(1)
      = κ(t−6 log k−log 20) + O(1).

Indeed for each modulus d≤5k≤log Y, every reduced class b has π(v;d,b)=Li(v)/φ(d)+O(v/(log v)³) uniformly for v≥Y, with an absolute implied constant after the fixed exponents are specified. Partial summation yields an error O(1/(log Y)²) per class. There are at most 1+Σφ(d)=O(k²) contributing classes with multiplicity, and log Y=k⁴. The estimate also includes the unrestricted prime sum for forbidden residue zero. No result on primes in progressions of modulus L is used.

At most K distinct primes in (Y,z] occupy forbidden nonzero residues for any surviving p. Their product m is at most z^K=X^(3/20). For fixed m and assignments of its primes to forbidden residues, CRT places p in one class mt+b. In an interval for the new variable of length N≤X/m+1, ignore the previous condition modulo L but keep all forbidden residues at q∤m. They remain distinct after the affine change. We may take N=floor(X/m)+1, so log N≥(17/20) log X.

Apply the arithmetic large sieve with Q=floor(sqrt N). Its denominator sums squarefree weights h(r)=product of ν(q)/(q−ν(q)) for r≤Q composed of the eligible sieving primes. In the full product over these primes, the normalized probability of selecting q equals ν(q)/q. The expected log r is at most (k+1)Σ_{q≤z}(log q)/q=O(k log z)=O((log X)/k). This is below (log Q)/2 for sufficiently large X, so Markov's inequality retains at least half of the product in the denominator. Removing all q|m from that product costs log at most O(K(k+1)/Y)=o(1). Finally −log(1−ν(q)/q)≥ν(q)/q. The absolute arithmetic large-sieve inequality therefore bounds each progression by

    O( X/m · exp(−κ(t−6 log k−log 20)+O(1)) ).

All constants in this display are uniform in the stratum, m and its assignments. Only the congruence classes of p in the sieve depend on these choices.

## Summing the exceptions

If m has j prime factors there are at most k^j assignments. Since these primes are distinct, the entire reciprocal sum is at most

    Σ_{j=0}^K (k Σ_{q≤z}1/q)^j / j!
      ≤ (K+1) (2e k t/K)^K.

For sufficiently large X the harmonic prime sum is at most 2t, and K≤2kt makes the terms increase up to K. Keeping j! here prevents a spurious factor of log t in the final exponent.

The sieve denominator gives a saving (1/200+o(1))t², counting only κ≥1+k/2. The exception multiplier costs at most

    (3/10000 · log(200e/3) + o(1)) t² < (0.0016+o(1)) t².

The subgroup count, all fixed multiplicative factors and the finite floor corrections cost exp(o(t²)). The remaining saving exceeds t²/500 for all sufficiently large X, including after adding the at most sqrt(X) small inputs. This proves the bound.

## Analytic inputs

- Montgomery and Vaughan, *Multiplicative Number Theory I*, Corollary 11.19, the Siegel–Walfisz theorem. [Authors' text](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/15.0_pp_358_396_Primes_in_arithmetic_progressions_II.pdf#page=24).
- The arithmetic large sieve for arbitrary forbidden classes with denominator Σμ²(r)∏ν(q)/(q−ν(q)). [EPFL, arithmetic large sieve](https://wiki.epfl.ch/tan-tnt/documents/TNT%202014-2015/Sheet%203.pdf).
- The ordinary bounds Σ_{q≤z}1/q=log log z+O(1) and Σ_{q≤z}(log q)/q=O(log z) suffice for the two uniform majorants above.

The local finite arithmetic and four conductor-34 kernel results are linked in [the registered-base calculation](engineered-reverse-sieve.md). This growing-bank estimate is a written analytic proof.
