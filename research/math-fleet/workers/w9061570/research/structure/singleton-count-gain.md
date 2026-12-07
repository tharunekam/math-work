# Finiteness in terms of the number of singleton prime factors

Let s be the number of primes of exponent exactly one in a fixed point of the decimal factor encoding. Write D(x)=10^(number of decimal digits of x) and G=10^27/402245102011858274169. For every repeated prime p its block has width-to-product gain at most g(p)=10D(p)/p², and ∏_p max(1,g(p))=G. A singleton has width-to-product gain 10D(p)/p<100. The fixed code is strictly below its full place width, so the product of the actual gains exceeds one.

Keeping all repeated primes p>100 and bounding all other gains from above yields

    ∏_{p repeated, p>100} (p/100) < 100^s G.

In particular every repeated prime is smaller than 100^(s+1)G, including those at most 100. Keeping instead the actual exponent dependence of one repeated prime p^e gives p^(e−2)<100^s G D(e)/10≤100^s G e. Indeed its actual gain is g(p)D(e)/(10p^(e−2)); the other repeated primes contribute at most G/max(1,g(p))≤G/g(p).

For every s≥0, 2^(7s+28)≥100^s G(7s+30). The seed is 2^28>30G. For s increasing by one the left side grows by 128, while the right grows by at most 100·37/30. At each subsequent exponent one more doubling dominates one linear increment. Thus every exponent in a fixed point satisfies e≤7s+29. SingletonGain.lean contains the cross-multiplied induction and its conversion into this exponent bound; the sequence-to-product linkage is an ordinary argument here, and the source awaits pinned Lean verification.

This bounds the complete literal prime-exponent prefix up to the last repeated prime using s alone. Indeed every earlier prime is smaller than that bounded prime and every exponent is explicitly bounded. A finite algorithm enumerates these prefixes by enumerating primes below 100^(s+1)G, selecting a strictly increasing subset and exponents from 1 through 7s+29, and keeping the prescribed singleton count. There is at least one repeated prime because a square-free input has a strictly larger code, as follows by appending p,1 to the leading positive singleton block.

If the terminal exponent is repeated, this is an effective finiteness theorem for all fixed points with a given number s of singleton primes. With s=1, all other possibilities have a bounded powerful prefix F with decimal code C and a single terminal prime q. For d positive decimal places they satisfy the exact equation

    (F−10) q = 10 C 10^d + 1,     10^(d−1) ≤ q < 10^d.

Here F>10, gcd(F−10,10)=1 and gcd(C,F−10)=1 follow from the positive equality and its numerator. For each prefix the admissible exponents d are empty or form at most one congruence class modulo the multiplicative order of 10 modulo F−10. The special modulus F−10=1 is handled directly and needs no group order. For d≥2 the digit inequalities reduce exactly to 10C<F−10≤100C, by integrality of F−10. For d=1 the lower-digit inequality can additionally permit F−10=100C+1, but that gives q=1 and fails the prime condition. Once the digit window holds, q>largest prefix prime removes at most an initial segment. Thus fixed points with exactly one singleton prime belong to an effectively finite set and an effectively finite union of prime searches in geometric progressions. This statement has no arity hypothesis and asserts no unproved prime values.

With s arbitrary and fixed, there can be at most s variable prime factors after the bounded prefix. All those terminal factors appear with exponent one in the registered encoding.

For exactly one singleton at the end, the effective search is smaller. The prefix omits both 2 and 5, since the fixed point ends in 1. Their gains are 25 and 4, so removing them exactly cancels the upper gain of 100 for the terminal singleton. Hence every repeated exponent satisfies 3^(e−2)<G D(e)/10≤Ge. The inequality 3^18>20G and monotonicity give e≤19, and then 3^16>10G improves this to e≤17.

The leading prime 3, if present, has (3D(e)+e+1)/3^e≤33/9 and costs at most 33/100 of g(3); if absent the saving is even greater. Let B=33G/10000. For the largest prefix prime p>3, retaining g(p) and the terminal gain gives p²<1000B D(p). Since D(p)≤10p this first gives p<10000B<10^8, hence D(p)≤10^8 and p<28,650,000 by integer comparison. The case p=3 already satisfies the same bound. Thus every effective prefix for the s=1 prime-progression search can use only primes below 28,650,000 and exponents at most 17. The exact window 10C<F−10≤100C further filters this bounded enumeration.
