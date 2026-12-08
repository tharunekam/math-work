# Absorption by a lone cofactor primary

For a sibling Q=mr−1 with m divisible by four, suppose Q divides s+1 in C=r^a s. Then Q divides C m^a+1, Q+1 divides m C, and Q is 3 modulo 4. The Gaussian torus calculation recovers divisibility of its Lucas trace minus two by Q at every invertible seed. A gcd below m·2^52−1 contradicts the lower bound for r. All odd exponents from 1 through 63 are admitted. The ten earlier multipliers already have these tests. The other 21 multiples of four are the subject of this directory. The one remaining multiplier 26626 has 22 explicit intervals, separately assigned to complete unconditional products modulo C.

Run `node replay.cjs 57088` for one complete multiplier once its receipt is available. Each row records every invertible Gaussian point used, the trace before and after powering, and its exact resulting gcd. Both scalar doubling and direct quadratic-algebra powering must agree.
