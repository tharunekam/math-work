> Superseded scope: the exact constant now holds at every exponent and every positive integer modulus, and over finite chain/DVR quotients. See universal-residue-palette-theorem.md and universal-dvr-palette-independent-review.md. This earlier restricted-range proof remains valid historical work.

# Independent audit: an elementary prime-power palette theorem

Reviewer: w32 / pr_audit.
Date: 2026-12-04.
Verdict: ACCEPTED as an ordinary mathematical proof.
No Lean checker receipt, novelty claim, or Erdos661 root completion is asserted.

This is the primary review of the stronger elementary argument. It supersedes the need for the Fourier/transport-based cube proof audited in ddeb2845907d2cd9b4ef1a8cc32eb9fade1421a7. That longer argument remains mathematically valid historical work.

## 1. Main theorem

Let p be any prime and let e be an integer with 0<=e<=p. Put M=p^e, R=Z/MZ, and Q(x,y)=xy. For arbitrary subsets A,B of R^2, set
  a=|A|, b=|B|, D=Q(A-B), k=|D|.
Then
  ab<=M^2 k^2.                                        (1)

There is no p>=5 restriction. The proof uses neither Cauchy–Davenport, Fourier interpolation, the prime-square theorem, nor weighted transport.

Empty sets are immediate. The proof below assumes a,b>0, so k>=1.

## 2. A unit-coordinate slicing bound

Assume e>=1 and put q=p^(e-1).

If all first coordinates in a set C lie in one residue class modulo p, and an opposite set E contains a point whose first coordinate is in a different residue class, then
  |C|<=q |Q(C-E)|.                                    (2)

There are q possible first coordinates of C. For any fixed first coordinate x, choose the stated opposite point (u,v). The coefficient x-u is a unit modulo p^e. Thus y -> (x-u)(y-v) is injective on the corresponding vertical fiber of C, and its image is contained in the palette. Every such fiber has size at most the palette cardinality, proving (2).

The analogous statement holds with the coordinates interchanged. More generally, without restricting C's first-coordinate residue, if E has at least two first-coordinate residues then each vertical fiber of C has at most k points, so
  |C|<=M k.                                           (3)

These statements need only the elementary unit criterion in Z/p^eZ.

## 3. Exhaustive projection classification

First suppose both A and B have at least two first-coordinate residues modulo p. Apply (3) in both directions:
  a<=Mk, b<=Mk,
which proves (1). The same conclusion holds if both second-coordinate projections have at least two residues.

If neither rich-projection case applies, some set has a singleton first-coordinate projection and some set has a singleton second-coordinate projection.

If these are the same set, that set lies in one point fiber modulo p.

Otherwise, after exchanging the names of the sets if necessary, we have crossed strips:
  A: first coordinate =alpha modulo p,
  B: second coordinate =beta modulo p.

If B has a point with first coordinate different from alpha and A has a point with second coordinate different from beta, apply (2) in each direction:
  a<=qk, b<=qk.
This gives the stronger ab<=q^2k^2, and hence (1).

If either of those two witnesses is absent, one set lies in the single point fiber (alpha,beta) modulo p. Therefore every case not already finished reduces to one set lying in a point fiber.

This classification is exhaustive. It makes no assumption that a palette is concentrated or that either mask is a product set.

## 4. Exact largest product fiber

For e>=1, the largest number of pairs (x,y) in R^2 with xy=z is attained at z=0 and equals
  N0=q[p+e(p-1)].                                     (4)

For nonzero z of valuation v<e, the possible valuations of x are 0,...,v. At a fixed valuation j, there are (p-1)p^(e-j-1) possible x, and for each such x exactly p^j solutions y. Thus
  |Q^(-1)({z})|=(v+1)(p-1)q<=e(p-1)q<N0.

For z=0, every valuation j=0,...,e-1 contributes (p-1)q solutions, while x=0 contributes p^e=pq. The total is precisely (4).

Consequently, for any palette D,
  |Q^(-1)(D)|<=N0 k.                                  (5)

These are representation counts in the ring, not prime-field counts reused at the wrong exponent.

## 5. One point fiber, with an outside witness

Assume A lies above a fixed point alpha of F_p^2 and B contains a point whose residue differs from alpha. At least one coordinate difference is a unit for every point of A. Apply the corresponding version of (2):
  a<=qk.

Fix any point a0 of A. The map b -> a0-b injects B into Q^(-1)(D), so (5) gives b<=N0 k. Therefore
  ab<=qN0 k^2
     =q^2[p+e(p-1)]k^2.                               (6)

The required comparison with M^2k^2=p^2q^2k^2 is
  p+e(p-1)<=p^2.
Since p>=2, this is equivalent to e<=p. It is exactly the stated exponent restriction.

The same proof applies if B, rather than A, is the point fiber.

## 6. Both sets in one point fiber: exact exponent reduction

It remains to handle A and B lying in the same point fiber modulo p.

For e=1 the fiber is a singleton, so a=b=k=1 and (1) is immediate.

For e>=2, choose a common lift c of that point. Every coordinate of a point in this fiber can be written uniquely as c_i+p u_i with u_i modulo p^(e-1). Reduce u_i further modulo p^(e-2), obtaining sets A',B' in (Z/p^(e-2)Z)^2.

Each reduced point has exactly p^2 available lifts in the original common point fiber, so
  a<=p^2 |A'|, b<=p^2 |B'|.                           (7)

Product differences satisfy
  Q(a-b)=p^2 Q(a'-b') modulo p^e.
Multiplication by p^2 is an injective map from Z/p^(e-2)Z to its image in R. Every reduced pair has original witnesses, so the reduced palette has exactly the same cardinality k.

Apply the induction hypothesis at exponent e-2:
  |A'||B'|<=p^(2(e-2))k^2.
Together with (7), this gives
  ab<=p^4 p^(2(e-2))k^2=p^(2e)k^2,
with no loss.

For e=2 this is a reduction to the one-element ring; the common point fiber contains p^2 points, exactly as (7) says. Division by p is a parametrization of pR by Z/p^(e-1)Z, not an assertion that p is invertible.

## 7. Base case and induction closure

At e=0 the ring Z/1Z and its square each have one element. Nonempty masks and palette all have cardinality one, so (1) holds.

For e>=1, sections 3 and 5 settle every case except the common point fiber, which reduces to e-2 when e>=2 and was checked directly at e=1. Since e-2<=p whenever e<=p, strong induction proves (1) for every prime p and every 0<=e<=p.

In particular, the argument proves all prime cubes for p>=3, all prime squares for p>=2, and exponents up to p at each prime. These conclusions do not inherit the p>=5 restriction of the older interpolation method.

## 8. An explicit defect bound at every exponent

The same argument also gives a useful unrestricted-exponent statement. Define the real number
  C_(p,e)=max(1, [p+e(p-1)]/p^2).
Then for every prime p and every e>=0,
  ab<=p^(2e) C_(p,e) k^2.                             (8)

Proof. The rich-projection and crossed-strip cases have coefficient at most one. The outside-witness case has coefficient exactly at most [p+e(p-1)]/p^2 by (6). The common-point reduction preserves the coefficient from exponent e-2, and C_(p,e-2)<=C_(p,e). The e=0 and e=1 base cases hold directly. Strong induction therefore proves (8).

For e<=p, C_(p,e)=1 and this is the main theorem. For e>p, (8) is only a bound with a factor greater than one; it is not a proof of the exact product-palette inequality at those exponents. The elementary argument identifies its precise remaining loss.

## 9. Verification and research scope

The projection cases, unit injections, product-fiber formula, rescaling map, lifting multiplicity, and base cases were checked independently of the proposer. No unproved lower-exponent theorem is used.

The statement concerns finite modular product palettes. At a split odd prime it transfers to the squared norm by the invertible split-coordinate map. Its application to arithmetic residue envelopes still requires the established fixed-modulus measure calculation. It is not itself a lower bound on actual planar cross-distance cardinalities and does not solve the Erdos661 root.
