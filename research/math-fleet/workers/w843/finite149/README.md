# The first upper-bound phase at cutoff 149

The Ziller–Morack witness gives 431 consecutive nonunits between two units at distance 432. Its shift is the published first choice for the 35th prime. The general lower proof and this witness already passed the original Lean checker in run 47598406562. The local replay independently checks every divisor and both endpoints.

For the upper bound, assign one residue class to each prime through 149 and consider the 432 sites numbered 1 through 432. Reflection about 433 exchanges the two parity choices. With the even class fixed to zero, the 1,155 possible residue assignments for 3, 5, 7 and 11 reduce to 173 source classes. The finite transport census checks each affine site image and its inverse residue identities for every prime. An obstruction for each source class would exclude a complete 432-site cover.

The first complete certificate fixes residue zero at 2, 3, 5, 7 and 11. For each possible residue modulo 13, its integer weights on the surviving sites have total mass greater than the sum of the maximum class masses for the remaining primes. Each remaining prime contributes at most its maximum. All 13 branches were independently checked, including 1,068 nonzero site weights. The smallest strict margin is one. Six negative fixtures (a missing branch, repeated site, already-covered site, nonpositive weight, inadequate mass and wrong parity) were each rejected.

Two further complete certificates fix the same four smaller classes and residues 1 and 2 modulo 11. Each of their 13 branches passes the same independent integer check. The full set of completed classes, source hashes, split and leaf counts, and minimum margins is in `sealed.json`.

Run `node replay.mjs` to reproduce the two phase maps, the lower witness and the sealed obstructions. The original source of the shift is https://arxiv.org/src/1611.03310v2/anc/remainders.txt. The remaining classes require exact integer certificates and an eventual formal assembly. The numerical search uses SciPy only to propose weights. Every accepted tree is independently checked with integer arithmetic.
