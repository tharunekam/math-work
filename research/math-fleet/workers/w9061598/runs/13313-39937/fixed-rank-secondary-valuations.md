# Uniform 2-adic valuations of three successor families

The registered starting reduction and its exact fork source are unchanged. This note concerns the isolated rank-five support and the exceptional rank-six support in the worker’s fixed-prime analysis. The numerical parts have two exact BigInt replays. The standalone Lean source supplies the generic passage from the least residue to a divisibility bound. Its stock verdict remains pending.

Let F=1238926361552897, P=93461639715357977769163558199606896584051237541638188580280321 and X=10321. For any of these three bases let K(v)=(b^(2^v)+3)/4. The exact bounds for positive odd d<2^4000, uniformly in v≥0, are

| b | v₂(K(v)+d)−⌊log₂ d⌋ at most | v at an extremum | modulus exponent there |
|---|---:|---:|---:|
| F | 22 | 1555 | 3606 |
| P | 26 | 171 | 3137 |
| X | 23 | 1059 | 3319 |

To see why the computation covers every v and d, square b repeatedly modulo 2^4098 and form K modulo 2^4096. The sequence reaches the fixed point 1 at v=4087,4087,4094 respectively. An independent implementation iterates K↦4K²−6K+3 modulo 2^4096 and reaches the same fixed points.

Write L for the least residue of −K modulo 2^4096. At column m≤4096, if 2^m divides K+d then d≥ L mod 2^m. The latter residue is positive because K is odd. In the low m bits, the distance from the leading one to the top of the column is the initial run of zero bits. Thus m−⌊log₂(L mod 2^m)⌋ is at most one plus the length of the longest run of zero bits in the entire 4096-bit word. Both implementations check this maximum, one by successive columns and one by maximal runs in a padded binary word. The smallest top-bit index of L over any v was 4085,4081,4085, respectively. Therefore no d<2^4000 can reach the cutoff column. The reproducible script also exhibits a specific d<2^4000 attaining each claimed bound.

For the exceptional rank-six pool of 90 small primes at 695f1dd731f53d2585b6c61b448ea1a17a5e9f17, the sum of all their v₂(q+1) is 615. A simple prime already supplied by a mandatory small shifted prime cannot divide a different shifted source. Removing 20 such primes leaves 70 whose product has 2396 bits. Suppose the remaining high simple prime slots consist exactly of four from the two fixed cyclotomic sources, one from C, and two from each of the three variable layers F,P,X. Every primary prime contributes one. For a prime variable layer M, write its successor K=d·t with one outside-pool prime t. Since d is odd, v₂(t+1)=v₂(K+d). The d for distinct layers are pairwise coprime and their product divides the 2396-bit product. Hence the sum of the three possible exceptional valuations is at most 2395+22+26+23=2466. If a variable layer supplies two primary prime divisors, the second contributes one, covered by the unused corresponding constant. Including all six even-exponent repeats, four fixed cyclotomic primes, one simple C divisor and three variable primaries, the valuation of the unitary product is at most 615+2466+6+4+1+3=3095. The binary exponent a is at least 3328 and the unitary identity requires a+1. This excludes the stated no-additional-prime configuration. No new bound for an arbitrary configuration is inferred from this computation alone.

## Rank-five fixed-C successor

Use the three surviving twelve-node forests identified at a76d806f2a4c416117bafc29d30febc37db8c043. Their remaining unsaturated low tips have respectively 64,128,64 subsets. If C has only its repeated factor r and a single simple s, write C=r^a s. A successor supported on known repeated primes and small distinct tips satisfies (s+1)/2=H r^b. Since r and s are 1 modulo 13312, H is 1 modulo 6656. All marked repeated primes are 1 modulo 512. Filtering the tip product modulo 512 leaves 4,2,2 subsets, including the empty subset in each row. Among the five distinct nonempty products only 79873 and 397156531711·1451917058047 admit a completion by powers of the fixed marked primes modulo 6656.

The exact root isolation argument and the primality/factorization assumptions are in the immutable earlier study 16087138655158dee9ba567fbe49312c46087d6a. Using only the prior native lower bound r>2^24, with no parity reduction, the exhaustive calculations covered 507212 direct candidate divisions and 25529849 exact integer roots, including the previous empty product. Exactly 637 roots passed the necessary residue test and none divided C. A supplementary run restricted to the five new nonempty subsets uses the independently surveyed r>2^43 bound and the forced parity of a. That run covered 314013 direct candidates and 4148231 exact roots, with 99 residue survivors and no divisor. All Newton roots are enclosed by explicit integer-power comparisons.

Consequently when C=r^a s, s+1 must supply a prime outside each applicable low-tip row and all the marked repeats. If an independently counted sole high spare is such a prime then its own valuation is bounded by the size of (s+1)/2. The separate rank-five endpoint combines this fact with the finite order filters on K_F and K_P supplied by the forest worker. This file establishes the residue estimates and the C-tip exclusions used at that endpoint.

Replay with Node on the three commands below. The 43-bit mode includes the empty product as a supplemental check.

```sh
node verify-secondary-valuations.cjs
node verify-rank-five-residual-tips.cjs 24
node verify-rank-five-residual-tips.cjs 43
```
