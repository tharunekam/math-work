# Seven forced primes in an uncharged repeated part

Use the assumptions and notation of [the twin-terminal argument](TWIN-MERSENNE.md). In the part for the repeated prime-power divisor, seven ordinary primes must occur:

    2X−1, 4X−3, 8X−1, 16X−3, 32X−7, 64X−15, 128X−31.

The second supplies the first. The last five form a chain, each term after the third supplying its predecessor. Additionally, 32X−25 cannot be a prime divisor of the unitary perfect integer.

Let r=2X−1, h=4X−3, t=8X−1 and k=16X−3. The twin-terminal theorem gives the terminals r,t and their respective selected parents h,k. At an edge v+1=cw, an even multiplier c<X has no odd prime factor. A factor other than 53 would itself be an ordinary child smaller than X. The part has zero 53-adic charge. Since c≡2 modulo 3, the only possible small multipliers are 2,8,32,128 and the subsequent odd powers of 2.

The prime exponents of the remaining Mersenne terminals are at least u+8. The value u+4 is divisible by 3 and u+6 by 5, because s≡2 modulo 3 and s≡4 modulo 5. By the geometric tail bound their paths contribute at most 1/[192(X−1)] in total.

A known vertex aX−b, with b+1≤a, contributes at most 1/[a(X−1)] to the sum of 1/(p+1). If its next possible multiplier is at least c, all preceding vertices on the path together contribute at most 2/[c(aX−b)−2]≤2/[ca(X−1)] whenever c(a−b)≥2. In what follows all upper bounds use units of 1/(X−1). The actual product gap is strictly above 1023/[1024(X+1)] and hence above 383/[384(X−1)] since 5X>6133.

## Two competing extensions

Write A=8h−1=32X−25 and B=2k−1=32X−7. Multiplication by 2 at h gives the composite 8X−7. Without A and B the least remaining multipliers at h,k are respectively 32 and 8. The four known vertices, the two extra segments and the other terminal paths contribute at most 15/16+1/64+1/64+1/192=187/192, contradicting the gap.

If both A and B are prime divisors of the perfect integer, each is ordinary and uniquely supplies its corresponding child. The two disjoint triples have product of weights (32X)²/[(32X−25)(32X−7)], strictly above (X+1)/X. Indeed (X+1)(32X−25)(32X−7)=1024X³−849X+175. The entire uncharged part has smaller product. Thus exactly one of A and B is an ordinary prime divisor in the part.

If A occurs, B is absent. Unless 2A−1 occurs, both the A and k segments must next use multipliers at least 8. The five vertices and tails contribute at most 31/32+1/128+1/64+1/192=383/384. But 2A−1=64X−51 is divisible by 7 and exceeds 7, since X≡2 modulo 7. This excludes A as a prime divisor and forces B.

Without C=2B−1=64X−15, the next multipliers at h,B would be at least 32 and 8. The same upper bound 383/384 forces C.

## The next prime

A multiplier of 32 at h gives 128X−97, divisible by 13 and larger than 13 since s≡5 modulo 6 and 4⁵≡10 modulo 13. With multipliers 2 and 8 already excluded, the next at h is at least 128. If 2C−1 were absent, any preceding vertex at C would have multiplier at least 8. The six vertices, the additional segments and the remaining terminals would contribute at most 63/64+1/256+1/256+1/192=383/384. This forces 2C−1=128X−31.

All claims about the excluded A concern prime divisibility. The proof does not require A to be prime as an integer. These are research deductions, with no native Lean receipt yet for the seven-prime assertion.
