# Exhaustion by the cycle length

For the registered cycle branch, let c denote the actual least positive return and write n−1=c·2^x with x≥1. The complementary binary word Q=(2^d−1)/n, where d is the order of 2 modulo n, has exactly c one-bits. Its least significant a=v₂(n−1) bits are ones because v₂(Q+1)=a. In particular c≥a=x+v₂(c), so every possible exponent occurs in the finite range

    1 ≤ x ≤ c−v₂(c).

This proves the completeness of a search bounded solely by c, with no bound on n assumed. For each indicated pair, `bounded_cycles.js` constructs n in exact integer arithmetic and tests its first positive return. It verifies a factor or certifies primality by trial division for every match. For every composite, it verifies 10^(n−1) mod n differs from 1. The Fermat-number divisors are drawn from the table cited in [the Fermat subfamily calculation](fermat.md). Their divisibility is checked independently.

The accelerated first-return loop uses the exact map on odd t<n. Put n−t=2^e u with u odd. While e≥2, the next iterate is (n+t)/2, so n−t halves and t strictly increases. Exactly e−1 steps can be grouped without overlooking a return to 1. The resulting t is n−2u. The code then takes one ordinary odd-part step, checks whether this returns to 1, and repeats.

At c≤2048 there are 2,096,129 parameter pairs and 506 first-return matches. Trial division establishes primality for 498. The composite matches are precisely F_5 through F_11 and 92673. For 92673 the true cycle length is 724, the quotient (n−1)/c is 128, and the base-10 modular power is 2935. None of the eight composites satisfies the period hypothesis. This establishes the registered implication throughout the entire cycle branch for c≤2048; it makes no assertion about the distinct Mersenne branch.

Run `node bounded_cycles.js 2048` to reproduce the arithmetic. The largest integer constructed exceeds 600 decimal digits. All arithmetic on n, residues and raw cycle values uses JavaScript BigInt.
