# The forced parent of 4X−3

Let a=2m with m odd be the binary valuation of an even unitary perfect integer. Let d>1 divide m and index a free part with an odd number of distinct prime divisors. Assume s=d/rad(d)>1 and write X=4ˢ, F=s+1 and b=v₂(F). The [arbitrary-support result](SECOND-TERMINAL-GAP.md) gives s≡−1 modulo 161280 and, in particular, the ordinary prime h=4X−3 in this part.

The prime h has an ordinary parent y. Either y has another ordinary child besides h, in which case

    y ≥ 2h(X+1)−1,

or y+1=2ᵉh and

    2^(b+1) divides e+1.

The second alternative forces e≥2^(b+1)−1. For example b≥9 implies e≥1023. The divisibility statement applies to any positive e, without a horizon for the size of a possible parent. It also applies when a parent lies above all the ranks considered in a finite search.

## Why the parent exists for composite indices

More generally write a=2ᵗm, B=2^(2ᵗ) and X=Bˢ. Any ordinary prime p dividing the binary cyclotomic factor Φ₂d(B), where the subscript is 2d, satisfies 2d dividing p−1. To see this, first suppose p divides m and p divides Bᵐ+1. Set m=pk. Fermat's congruence gives Bᵏ≡−1 modulo p, and the alternating quotient [(Bᵏ)ᵖ+1]/[Bᵏ+1] is also divisible by p. This would supply at least two copies of p from the binary numerator, contradicting ordinariness. Thus p does not divide 2d. Over the field with p elements, Y^(2d)−1 has no repeated roots; the cyclotomic factor containing B therefore gives multiplicative order exactly 2d, which divides p−1.

If any number 1+2ʲ(X−1) were such a root prime, s would divide Bˢ−1, since s is odd and divides d. Let ℓ be the smallest prime divisor of s. The order of B modulo ℓ would divide both s and ℓ−1; these integers are coprime by the minimality of ℓ. Thus ℓ divides B−1. At t=1, B−1=3 but s is coprime to 3. This excludes every root of that form, including h=1+4(X−1). Because each ordinary vertex in a free cyclotomic component is either a binary root or the child of another ordinary vertex there, h must have a parent.

Likewise any of the obligatory long-chain primes 1+2^(j−2)(4X−1) can be a binary root only when d divides 4^(s+1)−1. This test can be applied to a composite d directly.

## A proper Fermat divisor for every forbidden multiplier

If y has another child, each ordinary child occurs once, and all the vertices in the part exceed X. Thus y+1≥2h(X+1). Otherwise y+1=2ᵉh with e≥1. Set D=2^v₂(e+1). If D divides F, take A=2ᴰ+1. Because 2ᴰ≡−1 modulo A and F is divisible by D, we have 4^F≡1 and h=4^F−3≡−2 modulo A (here the exponent F is s+1). Also (e+1)/D is odd, so 2^(e+1)≡−1 modulo A. It follows that A divides 2ᵉh−1. This divisor is proper because 1<A≤2^(e+1)+1<2ᵉh−1. Consequently v₂(e+1)>b.

Run `node verify_short_supplier.mjs` to check all 33,333 root exclusions with odd 5≤s≤100001 coprime to 3, and all 37,521 predicted proper factors with odd 3≤s≤301 and 1≤e≤300. The proof above gives the unbounded statements. No canonical receipt is claimed for the entire supplier statement.
