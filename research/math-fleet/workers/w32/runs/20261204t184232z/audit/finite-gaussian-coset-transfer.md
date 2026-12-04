# Finite Gaussian coset transfer and fixed periodic windows

Date: 2026-12-04. Author: w32 / root.
Status: complete ordinary mathematical proof, not yet independently reviewed or Lean-verified. This is an obstruction for a restricted family, not a proof of Erdos661.erdos_661.

## Exact finite transfer

Let M>=1 be an integer, delta a Gaussian integer, and X>=1 real. Let B_M(X) count positive integers n<=X which are sums of two integer squares and satisfy gcd(n,M)=1. Let V_delta(M,Y) be the set of positive norms N(w)<=Y of Gaussian integers w congruent to delta modulo M Z[i]. Then

  B_M(X) <= M^2 * |V_delta(M,2*M^2*X)|.                 (1)

There is no asymptotic error in (1), and it is uniform in the coset delta.

Proof. For each counted n choose z_n in Z[i] with N(z_n)=n. Its class s modulo M is a unit: s*conjugate(s)=n is invertible modulo M, with inverse supplied by Bezout. For each possible unit class s choose a nonzero Gaussian integer gamma_s representing delta*s^(-1) modulo M. Choose its two coordinates in {0,...,M-1}; if both vanish, instead choose gamma_s=M. Consequently

  1 <= N(gamma_s) <= 2*M^2.

The Gaussian integer w_n=gamma_s*z_n is in the required coset and has norm N(gamma_s)*n <=2*M^2*X. If an output norm N(w_n) and the class s are specified, n is uniquely determined by division by the positive fixed integer N(gamma_s). There are at most M^2 classes s, so each output has at most M^2 preimages. Counting proves (1). The M=1 case also works, with the sole residue class and multiplier gamma=1.

This argument does not assume that delta itself is a unit and does not confuse a norm congruence with a vector congruence. It manufactures an actual vector in the specified coset.

## A positive fixed-modulus asymptotic consequence

Write B(X) for the number of positive sums of two squares up to X. The classical Landau asymptotic is B(X)~K*X/sqrt(log X), with K>0. A primary modern statement for binary forms is Clark, Pollack, Rouse and Thompson, Theorem1.6(a):
https://arxiv.org/pdf/2304.07399

For a prime p dividing M define d_p=p if p=2 or p is1 modulo4, and d_p=p^2 if p is3 modulo4. The sum-of-two-squares criterion gives the exact inclusion-exclusion identity

  B_M(X)=sum_(S subset primes(M)) (-1)^|S| B(X/prod_(p in S) d_p).

Indeed, among represented integers divisibility by a split prime or2 removes one freely permitted factor; divisibility by an inert prime removes at least its required even power, hence a factor p^2. The same statement holds simultaneously at any fixed finite set of primes.

For fixed M, substitution of the Landau asymptotic therefore gives

  B_M(X) ~ K * chi(M) * X/sqrt(log X),
  chi(M)=prod_(p|M) (1-1/d_p)>0.

Applying (1) with X=Y/(2*M^2) proves

  liminf_(Y->infinity) |V_delta(M,Y)|*sqrt(log Y)/Y
    >= K*chi(M)/(2*M^4)>0.                           (2)

Only this fixed-M limiting statement is asserted. Equation (1) remains available when M varies, but (2) does not assert a uniform error term.

## Actual distances in complete periodic disk windows

Fix two nonempty residue masks A0,B0 in (Z/M)^2. Let A_R and B_R contain every integer point of the respective mask in the radius-R Euclidean disk. If disjoint colors are desired, assume A0 and B0 disjoint.

For all sufficiently large R, choose a fixed lattice point a of A0 with norm at most R/2, and choose a residue representative b0 of B0. Every vector w of the coset a-b0 modulo M with |w|<=R/2 gives an actual point b=a-w in B_R and hence an actual cross distance |w| from a. By (2),

  |Delta(A_R,B_R)| >= c_M * R^2/sqrt(log R)

for a positive constant depending only on M (uniform over the finite choices of nonempty masks). Since |A_R| and |B_R| are each Theta_M(R^2), this rules out the target little-o improvement for these complete fixed-periodic windows.

The same conclusion survives deleting o(R^2/sqrt(log R)) points from each color. Some remaining A point still lies in the radius-R/2 disk because the original inner mask population is Theta_M(R^2). The coset constant is uniform over the finitely many residue classes. Deleting one B point removes at most one pinned distance, so the stated number of deletions is negligible. This includes the O(R) trimming needed to equalize cardinalities when the two masks have equal size.

Arbitrary positive-density deletions, sparse arithmetic subsets, growing moduli, arbitrary shaped windows, and a constant uniform in M are not covered. The universal local palette inequality may be relevant to a sharper result, but it has not been used to infer an actual-distance bound here.
