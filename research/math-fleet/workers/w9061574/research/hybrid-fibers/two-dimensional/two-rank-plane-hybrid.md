# Two unimodular affine families cannot close the Erdős 203 exponent plane through 90 million

Fix two integral forms t=A k+B l and u=C k+D l with AD−BC=±1. Give each any finite prime rows p≤90,000,000, with arbitrary multiplier phases, provided the prime row is a congruence in its assigned scalar form. Grant in addition an arbitrary singleton exponent pair modulo each of any finite set of odd primes, and one arbitrary singleton modulo 4. There are positive exponent pairs outside every supplied prime congruence and all those singleton grids.

This statement allows both coefficients in each row to be nonunits modulo some prime powers, and all choices of the two unbounded coefficient vectors. It does not require the supplier primes to be disjoint between the two upper estimates. Every class among the 6,912 projected first directions modulo 2³·3²·5·7 passes. The worst guaranteed conditional deficit in **both** scalar families is at least 20,963,935,872/618,475,290,624.

## Assigning each exceptional point to a scalar

An invertible integer coordinate change turns any exceptional point into a single ordered pair of scalar residues. To avoid it, designate one scalar to avoid its one specified residue. Enumerate the 16 ways to designate the four small moduli 4, 3, 5 and 7. Assign every prime q≥11 to the second scalar. Prime conditions absent from the actual problem can be included as extra restrictions: any residue can be excluded there. For a finite system it suffices to treat the primes dividing its scalar period and the finitely many actual exceptional moduli.

For an odd q assigned to a scalar, conditioning that scalar to avoid one residue class modulo q increases the maximal density of a row of period e by q/(q−1) if q divides e. If q does not divide e, the density is unchanged. This follows by counting the remaining residue classes and using CRT, and it holds for every possible row intercept. If the modulus-4 exception is assigned to this scalar, the density increases by at most 4/3 when e is even and is unchanged when e is odd. For the second scalar set
`e'=e·∏_{q|e,q≥11}(q−1)/q`.
This is an integer. The initial tail-adjusted row weight is at most 1/e'; it is at most 1/e for the first scalar. The small assigned modulus factors multiply these weights as above.

## The whole-direction check

Use the prime-order computation and projective compatibility test in `rank-one-plane-cutoff.md`. For every first projected direction and each small-modulus allocation, sum upward-rounded weights of the compatible primes. Independently maximize the second score over projected directions whose reductions modulo each of 2,3,5,7 differ from the first direction. Such transversality is necessary for determinant ±1. The maximization runs one coordinate at a time. For each block it keeps the largest and second-largest score from distinct directions modulo the residue prime, and selects the appropriate value excluding the current class.

In each first direction the checker chooses the allocation maximizing the smaller of the two guaranteed deficits. The table counts, in numerical mask order (bits 0,1,2,3 correspond to assigning 4,3,5,7 to the first scalar), are
`0,375,16,75,0,0,29,94,0,71,13,66,0,145,696,5332`.
They sum to 6,912. At the least favorable first-direction index, 35, allocation 13 suffices. The two conditional score bounds there are 551,830,117,194 and 597,511,354,752 in units of 1/618,475,290,624. The latter is the restrictive value. All weights, maxima, and differences are exact integers; the initial division rounding is upwards.

Both scalar spaces therefore have a missing residue in their respective assigned restricted sets. Choose one of each. Unimodularity realizes the pair simultaneously modulo the common finite period. Lifting by positive multiples of that period gives arbitrarily large positive exponents. This proves the two-family obstruction including the algebraic exceptions.

For the original odd-power exceptions (0,0) mod q, one can avoid all odd primes simultaneously even without listing them. First ensure for each odd q dividing the finite construction modulus that the exponent residues are not both 0 modulo q, using their assigned scalar conditions. Choose a positive k in its residue. At each odd prime divisor of k outside the modulus, choose l=1 modulo that prime while preserving l's existing residue. CRT constructs such a positive l. The resulting exponents have no common odd prime.

```bash
node two_rank_plane_hybrid.mjs
```

The checker enumerates all 5,216,952 primes in [5,90,000,000]. The conclusion gives an obstruction to this structured two-family certificate for the open root. It leaves affine systems with more directions, nonunimodular pairs, and larger prime suppliers available.
