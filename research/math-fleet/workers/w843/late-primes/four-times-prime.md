# One new class below the four-times-prime threshold

Let p be the only added prime above z ≥ 3, and let G = Y(z) + 1. If G < 4p, in any interval completely covered after adding p, every pair of distinct survivors of the earlier sieve is separated by exactly 2p. Hence there are at most two, and Y(x) + 1 ≤ 2G + 2p.

All old survivors have the same parity and the same class modulo p. Given two old survivors u<v, there is another at distance at most G from u and no later than v. Its distance is a positive multiple of 2p smaller than 4p, so it must be u+2p. If v were any farther, the same argument would produce u+4p. Those three sites take every class modulo 3 and one was therefore removed by the earlier sieve. For the bound on Y(x), apply the old gap bound both to the first block of G sites and to the last block of G sites in an interval of length 2G+2p.

The checked finite 73 examples have G=174 and p=73. At an optimal cover, the old survivors do in fact appear in pairs at distance 146. The new theorem applies without assumptions on the number of sites in the new interval.

The separate exhaustive cyclic test includes all eligible nonempty subsets of the allowed mod-2 and mod-3 classes over one period 6p for p=5 and p=7. It verified 702,264 prefix/residue choices with G<4p and 12,600 gaps with exactly two deleted survivors. At the boundary G=4p there are cyclic models in which a single new class removes every old survivor; those synthetic models witness sharpness of the simple parity/3/gap assumptions. Run `node four-times-prime.mjs` to reproduce the data. The Lean source's pinned compiler run is pending.
