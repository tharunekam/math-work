# Searching for a fifth row by signed products of four square roots

Let five distinct integer columns be selected from one of the four-by-six square-additive grids collected by Thomas Egense and Jarek Urpala. A fifth rational row is an offset t for which all five t+c are rational squares. Write their nonnegative roots as x_i=u_i/q. All roots have the same reduced denominator: an integer shift of a fraction with reduced denominator q² has the same reduced denominator. Zero and negative offsets are allowed. A rational row extending five of the columns would suffice for the original natural-number problem after square scaling and a common translation of the two sets in opposite directions.

## From prime powers to disjoint products

At each odd p^e exactly dividing q, equality of the squares modulo p^(2e) makes the unit numerators equal up to sign modulo p^(2e). At 2^e exactly dividing q with e≥2, take signs modulo 2^(2e−1): the gcd of the sum and difference of two odd units has 2-adic valuation one. For e=1, all units agree with both signs modulo 2. The product of these effective prime-power moduli is q² for odd q and q²/2 for even q.

Assume at most four effective sign choices: equivalently ω(q)≤4 for odd q, or ω(q/2)≤4 for even q, where ω counts distinct prime factors. Reducing a tuple of at most four signs by simultaneous negation leaves at most eight classes. If two root classes agree, a signed difference of numerators is divisible by the entire effective modulus. This case belongs to the separate two-anchor divisor search. Otherwise label the ten unordered pairs with the product of their classes. Two pairs agree. Shared indices would cancel, forcing two root classes to agree, so the pairs are disjoint. Some four distinct roots then have 2(x₁x₂ ± x₃x₄) integral, by the Chinese remainder theorem. The two-anchor and product searches are both necessary for this coverage statement.

## The exact finite calculation

Write a,b,c,d for the four columns in the selected order and use e=+1 or −1. Set N=2(x₁x₂+e x₃x₄) and M=2(x₁x₄+e x₂x₃). Expansion gives

    N² − M² = 4(a−c)(b−d).

The right side is a nonzero integer. Since a rational number whose square is an integer is itself an integer, N integral implies M integral. Exchanging c,d gives the same conclusion for the third pairing with square difference 4(a−d)(b−c). Thus the search can choose any ordering, including one minimizing the divisor count. Reversing which pair appears first preserves the absolute value.

Enumerate positive complementary factors r≤s of 4|(a−c)(b−d)| with equal parity. For positive signed difference take |N|=(s+r)/2. For negative signed difference take |N|=(s−r)/2. Retain values for which N²−4(a−d)(b−c) is an integer square. With F=(t+a)(t+b), G=(t+c)(t+d), every possible t satisfies

    (N² + 4(F−G))² = 16 N² F.

When N=0, solve F−G=0 directly. Its linear polynomial cannot be identically zero because the unordered pairs of distinct columns differ. When N≠0, the displayed equation is at most quadratic and cannot be identically zero: F would then be a square in Q[t], whereas its two roots are simple. The implementation treats the linear, constant and zero-discriminant cases, tests rational roots by exact integer arithmetic, rechecks all four square values and the signed-product condition, then tests all remaining columns.

The manufactured tests include an odd four-prime denominator, twice that denominator with neutral modulus two, and a nontrivial power of two with three odd primes. All five individual projective sign classes are distinct in each fixture, so recovery requires a disjoint product collision. A five-prime affine-independent fixture has no qualifying product. These controls check both that the new mechanism finds real rows and that its prime-support restriction matters.

## Reproduction

From this directory, using Python 3:

    python3 pair_products.py --seeds ../../rational-fifth-row/seeds.json --output pair-products-result.json

The seeds originate in the published Urpala–Egense tables. Their extraction and the independent two-anchor method are recorded in [the preceding search](../../rational-fifth-row/split-denominators.md). The executable result records every additional four-column row and every new five-column row separately. Catalogue restrictions apply only to extensions of these fixed grids.
