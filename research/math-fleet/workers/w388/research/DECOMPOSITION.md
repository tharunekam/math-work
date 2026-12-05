# Erdős 687(i)

The registered question asks for an independent explicit scale f and an eventual two-sided constant-factor estimate for Y(x). The canonical placeholder has type ℕ → ℝ. A proof requires both numerical inequalities with the same f. The stored upstream skeleton still has open proof obligations.

## Consecutive reduced residue gaps

List consecutive integers coprime to a primorial P as a periodic ordered sequence. After adjoining a new prime q, deleting multiples of q joins adjacent gaps. A consecutive run of old reduced residues can all disappear only if every consecutive difference internal to the run is divisible by q. Neighboring endpoints must survive. A translate by P can realize any prescribed shift modulo q because P is invertible modulo q.

First prove the exact translation and deletion laws with their endpoint conditions, including the empty run. For q larger than the largest old gap, two consecutive old residues cannot both be deleted. In that range, the new maximum gap is the largest sum of two adjacent old gaps. For general q the admissible consecutive runs may be longer. Test that distinction against exact wheels and retain witnesses for both attainment and the reverse inequality.

An asymptotic proof still requires uniform estimates for these runs through many successive primes. An exact wheel recurrence alone does not supply the rate f. The known lower estimate in the canonical source and the proved part (ii) upper estimate set independent benchmarks.

## Prior work and scope

François Brunel's first-owner transfer and product thinning are archived at https://github.com/francoisbrunel/open-math-agents/commit/12a9f5d8f7fd3a39b7e3fafe4c5c168491243bb2. W66's separate task on part (iii) concerns upper bounds of order x^(1+ε) and translated interval moments. This branch studies the sorted wheel gaps for part (i). No root verdict or submission has been produced.
