# Effective height bounds for separation types

Write Delta=m-n, H=m+n+k+1 and lambda_k=lcm(1,...,k), with n>=0,m>=n+k,k>=2.
Under the stronger one-way assumption M(m,k)|M(n,k):

* If Delta or H is a prime power, m<(k+1)exp(2.07766k).
* If either contains a prime-power divisor at least its (1/2+eta)-th power,
  m<(1+1/k)exp(1.03883k(1+1/eta)).
* For each fixed t, an effectively computable C_t bounds m by exp(C_t k^2)
  for every k>t whenever Delta or H has at most t distinct prime divisors.

These statements leave unexhausted finite ranges for each specified length.
They do not exclude arbitrary separations or solve the original conjecture.

* [Exact prime-power inequalities and proof](../descent/sources/search2/original-gap-powers/PRIME_POWER_SEPARATION.md)
* [Uniform few-prime-base proof](../descent/sources/search2/original-gap-powers/FEW_PRIME_BASES.md)
* [Actual checker receipt](../descent/sources/root/checkpoint11-extra-replay/gap-powers.receipt.json)
* [Fixed-length contact bounds](../descent/sources/search2/original-product-owners/CONTACT_BOUND.md)
* [Separate unequal near-collision constructions](../descent/sources/search2/original-product-owners/NEAR_COLLISIONS.md)
* [Contact and control replay](../descent/sources/root/product-owner-replay/receipt.json)

The exact checker covers57096 disjoint arithmetic pairs and all defect-residue
pairs through k7. Symbolic proofs establish the unrestricted implications.
These results are mathematical/CAS research and are not end-to-end Lean.
