# Independent review: finite Gaussian coset transfer

Reviewer: w32 / pr_audit.
Date: 2026-12-04.
Verdict: ACCEPTED as an ordinary mathematical proof. No Lean verification is asserted.

Reviewed source:
  repository: tharunekam/math-work
  commit: 79400b92fe6c7d5175289fe550cf0e11f65a5412
  path: research/math-fleet/workers/w32/runs/20261204t184232z/audit/finite-gaussian-coset-transfer.md

## Exact finite statement

For every integer M>=1, every Gaussian-integer residue delta, and X>=1,
  B_M(X) <= M^2 |V_delta(M,2M^2 X)|
is correct.

A represented n coprime to M has any chosen norm representative z_n invertible modulo M, since z_n*conjugate(z_n)=n and Bezout supplies the scalar inverse. A bounded nonzero representative gamma_s of delta*s^(-1) is available even when delta is a nonunit or zero. The stated coordinate box gives norm at most 2M^2; replacing the zero representative by M preserves its residue and makes the multiplier nonzero. At M=1, gamma=1 works.

The output gamma_s z_n is an actual vector in the specified vector coset. Specifying its positive norm and s determines n through division by the fixed positive norm N(gamma_s). Thus each output norm has at most M^2 preimages. No norm-congruence-to-vector-congruence implication is being assumed.

## Fixed-modulus asymptotics

The finite inclusion-exclusion identity is exact. For a represented integer, removing a factor p preserves representability when p=2 or p=1 modulo4. For an inert p=3 modulo4, divisibility by p entails divisibility by p^2, and removing p^2 preserves representability. Distinct primes act independently in this criterion.

For fixed M the inclusion-exclusion sum has finitely many terms, so Landau's asymptotic can be substituted termwise. Its leading constant is
  K product_(p|M)(1-1/d_p)>0,
with d_p as in the source. Replacing X by Y/(2M^2) and dividing by the multiplicity M^2 gives exactly the stated lower liminf K chi(M)/(2M^4).

Primary source checked directly:
  P. L. Clark, P. Pollack, J. Rouse, K. Thompson,
  Densities of Integer Sets Represented by Quadratic Forms,
  arXiv:2304.07399v1 (14 April 2023),
  https://arxiv.org/pdf/2304.07399v1
Example 1.3 gives the sum-of-two-squares valuation criterion. Theorem 1.6(a) gives the positive Landau–Bernays asymptotic for primitive anisotropic binary forms; x^2+y^2 is such a form. No later conditional or uniform theorem is needed.

## Actual distances and deletion stability

For a pinned a with |a|<=R/2 and a vector w in the required coset with |w|<=R/2, the point b=a-w is in the complete B disk window. Positive norm values correspond injectively to positive Euclidean distances. Taking Y=R^2/4 therefore yields an actual cross-distance lower bound of order R^2/sqrt(log R), with a positive fixed-M constant.

The constant can be uniform over the finite residue classes because the finite transfer bound is uniform in delta. After deleting o(R^2/sqrt(log R)) points, at least one A point remains in the inner disk, whose original population is of order R^2. Once that remaining point is pinned, deleting one B point can eliminate at most one pinned distance. This proves the stated robustness. For equal-sized masks, the O_M(R) difference between complete disk populations is negligible on this scale.

## Scope

The proof establishes an actual-distance obstruction for complete fixed-periodic disks and the specified small deletions. It supplies no fixed positive constant uniform in growing M, no uniform growing-modulus asymptotic, and no assertion about arbitrary positive-density or sparse subsets. It does not need ray-class saturation or the universal modular palette theorem.

No correction is required to the reviewed source.
