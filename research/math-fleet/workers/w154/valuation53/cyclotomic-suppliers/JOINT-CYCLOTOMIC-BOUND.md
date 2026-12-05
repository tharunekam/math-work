# Three distinct odd primes at the smallest remaining repeated-53 exponent

Let n be unitary perfect with 53 its unique repeated odd prime, and suppose v₅₃(n) = 262144 and v₂(n) = 2m with m odd. Then **m has at most three distinct prime factors**. If m has at least two distinct prime factors, its complete exponent pattern obeys the following bounds, with p, q, r distinct odd primes and all displayed exponents positive.

| Form of m | Necessary condition |
|---|---|
| pᵇqᶜ | bc ≤ 10 |
| pᵇqᶜrᵈ | bc + bd + cd ≤ 12 |

In particular, a binary half-exponent m with at least two distinct prime factors has at most 27 positive divisors. The bases p, q, r and the exponent of a lone prime power remain unbounded by this argument.

## Combining the capacities of disjoint cyclotomic parts

Use the forest partition, four canonical prime sets C, and normalized cyclotomic windows from [CYCLOTOMIC-SUPPLIERS.md](CYCLOTOMIC-SUPPLIERS.md). If a=2m<64, the displayed conclusions follow directly from m<32. Otherwise one of the four canonical sets occurs. Put E=262144, U=2/W(C), Q=3932160/3932159 and S=10¹². A part is called disjoint here if it contains none of the primes in C. At most 3, 5, 6, or 6 nontrivial parts can meet C in the four respective cases.

Consider any collection of disjoint parts. Their true weights Wᵢ are ≥1 and satisfy ∏ Wᵢ < U. Consequently

    Σ Tᵢ ≤ E,             Σ (Wᵢ−1) ≤ ∏ Wᵢ−1 < U−1.

The second inequality follows by expanding the product of 1+(Wᵢ−1). For a squarefree divisor d define c as in the preceding proof. In the original unscaled window let y denote the dyadic multiple of 53^Tᵢ equal to Wᵢ C_d/4^φ(d). Then y lies in [c/Q, cQU] and Wᵢ ≥ y/(cQ). Give each possible t,y the nonnegative integer cost

    g = floor(S · max(0, y/(cQ)−1)).

Thus Σg ≤ floor(S(U−1)). The normalized calculations in both verifiers multiply the window and y by 2 when the unscaled window lies below 1, which preserves y/(cQ).

Suppose m has four distinct prime divisors. Select four, including 3 if it divides m. Their nonempty subsets give 15 distinct squarefree divisors. When 3 is absent, the numbers in the four window categories (3 absent even, 3 absent odd, 3 present even, 3 present odd) are (7,8,0,0). When 3 is selected these counts are (3,4,4,4). In each of the four prime sets C, exhaustive arithmetic for 0 ≤ t ≤ E gives the same minimum values of **64t+g** in those four categories: 5,202,215, 7,445,250, 5,363,910 and 7,283,555. Discard the largest category costs allowed by the number of components that can meet C. The sum of the retained costs would have to be ≤64E+floor(S(U−1)).

| Extra primes in the canonical set | Parts that can meet C outside {3,5} | Lower floor, 3 absent | Lower floor, 3 selected |
|---|---:|---:|---:|
| 3301, 8191, 16381, 26407 | 3 | 580257 | 580257 |
| 3391, 6781, 13567, 53887 | 5 | 514701 | 517228 |
| 3391, 8191, 13567, 16381 | 6 | 665640 | 670693 |
| 3391, 8191, 13567, 27127 | 6 | 287796 | 292849 |

Each lower floor is floor((sum of retained minimum costs − floor(S(U−1)))/64), computed under the assumption t ≤ E. Each exceeds 262144. Thus m has at most three distinct prime factors.

## Bounding repeated factors of m

The integer m is not divisible by 9. Otherwise 37 divides 4⁹+1 and hence 4ᵐ+1. The unitary component 37+1 forces the ordinary prime 19; its component 19+1 and the binary seed both supply 5, a contradiction. The preceding proof also excludes 5 and 7 from m.

Take a nonsquarefree d ∣ m with a positive even number of distinct prime factors. Write r=rad(d) and s=d/r. Every prime factor of s is at least 11, so s≥11. Möbius inversion now gives the normalized factor R=C_d/4^φ(d) as the product of (1+xʰ)^μ(r/h) over h∣r, where x=4^(−s). The h=1 term is 1+x. The other h are odd and at least 3, so

    R ≥ (1+x) · (1−x³/(1−x²)) > 1.
    R ≤ 1/(1−x/(1−x²)) ≤ Q.

The strict inequality follows from 2x²+x³<1 for 0<x≤1/4. For the last inequality use x≤4⁻¹¹ and 1−x²≥15/16. Therefore an avoiding part of this type requires 1<y≤QU and Wᵢ≥y/Q. In particular t=0 is impossible, since the interval contains no integral power of 2. The same cost calculation with c=1 gives a minimum **400t+g = 36,028,055** in each profile. Adding back the parts that could meet C yields respective upper bounds 6, 8, 9 and 9 on the number of these divisors. At most nine occur.

For m=pᵇqᶜ, the number is bc−1. For m=pᵇqᶜrᵈ it is (bc−1)+(bd−1)+(cd−1). The displayed conditions follow. For the divisor-count conclusion, bc≤10 gives (b+1)(c+1)≤22. In the three-prime case order b≥c≥d. If d≥2 the only possibility is (2,2,2). If d=1, then (b+1)(c+1)≤13 and τ(m)≤26. Thus τ(m)≤27.

## Reproduction

The Python program obtains independent enclosures for exact powers at strides of 512, then checks every possible window hit by unrestricted integer cross-products. The JavaScript verifier advances normalized powers one exponent at a time with outward-rounded 144-bit endpoints. It rejects an unresolved window or floor; no such case occurred. The two output files were byte-identical. These finite arithmetic checks support the mathematical argument above. Its full Lean formalization and the general uniform bound on v₂(n) remain open.

```sh
python3 verify_joint_costs.py > python.json
node replay_joint_costs.mjs > node.json
cmp python.json node.json
cmp python.json joint-costs.json
```
