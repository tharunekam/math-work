# Exact-doubling obstruction for Erdős 30

The registered step [R3.H1.R1.H1](https://www.lefttosolve.com/p/Erdos30.erdos_30.R3.H1.R1.H1) asks for eventual exact doubling at square lengths. An earlier desk note by @tunwinlat on 1 December 2026 gave a qualitative refutation. The source here adds a bounded dyadic witness for every exponent and writes the negation with the registered real casts. The site currently accepts only a positive solution for this step.

Fix a ≥ 2, set q = 2^a and let m = q−1. The prime-power predecessor construction gives h(m²) ≥ q. If all a+1 transitions from m through qm obey exact doubling, iteration gives h((2qm)²) ≥ 2q². Lindström's bound at n = 2qm gives h(n²) ≤ n + √n + 1. Since √n ≤ 3q/2 and 3q/2 + 1 < 2q, this is strictly below 2q². Thus some j ≤ a satisfies 2h((2^j m)²) > h((2^(j+1)m)²). Its base lies in [m, m(m+1)]. Such bases occur beyond every threshold.

The original prize and its approximate-doubling step permit subpower errors. A strict drop of one or more by itself leaves those statements open. The imported general upper estimate is credited in `CanonicalLindstrom.lean`. The checked input for the lower construction is `W38.PrimePowerEmptyArc.prime_power_square_predecessor`. Check the resulting Lean declarations against their actual job before using them in any filing.
