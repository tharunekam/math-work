# An effective lower exponent within 10^(−28) of one

Let Z(X) count actual prime roots m≤X, m≥23, at which the original input m²+11 admits no axis prime witness. The infinite doubling theorem eab9b3288db942306a179bb83c68656f006b5527 gives, using the larger seed here,

    Z(X) ≫ X^(1−10^(−28)) for every sufficiently large X,

with an effective threshold. This is a fixed exponent strictly less than one, and it gives no positive lower bound for the proportion of all primes. It does show that restricting a proof to axis primes fails at this many actual, unbounded original prime roots.

Starting from the original 2,162,160-period certificate, 37 nonempty lifts and a final 47-fold lift yield L_0=9888905459623703186974934643609600000. The composite exact certificate has 737 prime moduli, a 3265-digit root modulus and 42494 verified new modular evaluations after the initial period. All new lifts and congruence projections, including exclusion of equality with all 737 prime divisors, are rechecked together by verify.cjs. The root class still has square 3 modulo 13. The only ordinary index residues are ±3 modulo L_0, and only square residues ±4 modulo L_0/2.

The odd part of L_0 is A=301785444934805395110319050403125, with exact 2-adic valuation 15. In the same unbounded doubling construction choose d_o=A/65=4642852998997006078620293083125 and d_s=A/3055=98784106361638427204687086875. They are distinct odd divisors. At the first step the primitive ranks are 2^15·65 and 2^15·3055, so they contain precisely the required factors 16,5,13 and (for the second) 47. At each subsequent step these ranks double. Every argument of the preceding theorem applies including the guarantee that the two primitive primes are fresh, the elimination of all their equality cases modulo 13, and the exclusion of both infinite Fibonacci lines.

The growth constant is σ=3120/A, so a modulus covering every m≤X has exponent η=4σ=12480/A. Maynard's effective prime-progression lower bound loses at most 3η/2 in the exponent, up to arbitrarily small fixed slack. The exact comparison 18720·10^28 < A supplies strict slack for the stated effective exponent and absorbs the remaining logarithm and fixed multiplicative constants. The ineffective theorem allows every exponent strictly below 1−12480/A. The finite statement at the seed alone excludes all axis witnesses up to F_4944452729811851593487467321804799996; the power lower bound uses infinitely many further primitive-divisor levels, not a finite extrapolation.

The attached receipt is independent of the heuristic order in which residue classes were selected. It certifies the precise 38 nonempty lifts, their combined periodic endpoint, and zero unresolved small primes. The unrestricted A154258 existence question is open.
