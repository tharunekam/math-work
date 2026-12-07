# Exact congruence criterion for signed midpoints

Let n and j be integers, N=24n, f(z)=z³−z and c=N−2j³+2j. In the generalized square-pyramidal problem x=2a+1, y=2b+1, j=(x+y)/2 and r=(x−y)/2. The equation on this particular signed fiber is

    f(z)+6jr²=c,    z odd,    r≡1+j (mod 2).

**Theorem.** The fiber has a real point and an integral point over every ring of p-adic integers, with the indicated parities at 2, if and only if f(z)=N has a solution modulo every prime dividing j. Equivalently, one can solve the fiber congruence modulo every positive integer, imposing these parities as extra congruences. The statement includes j=0, interpreting every prime as a divisor of zero. For j≠0 there is also an equivalent single finite test: z³−z≡N mod |j| has a root. Local roots of f(z)=N at every divisor of j lift through its prime powers (using the two small-prime charts below at 2 and 3), then combine by the Chinese remainder theorem. The choice of r may depend on the place. The theorem does not assert the existence of a single rational or integral point.

Necessity follows by reducing the equation at any p dividing j. Over the reals, set r=0 and use the surjectivity of the real odd-degree cubic.

## Completion at primes above three

Fix a prime p>3. Every value of f on the field F_p has a simple preimage. Indeed, if f'(z)=3z²−1=0, then f(−2z)=f(z) and f'(−2z)=3. Therefore when p|j, take r=0, choose the simple preimage of N mod p, and lift z with r fixed. At p∤j, the residues c−6jr² take (p+1)/2 distinct values as r varies. The value set of f has (2p+χ_p(−3))/3 elements, and the two sets intersect in at least ceil(p/6) values. Choose a point of intersection and a simple preimage. Fix an integer representative for r and apply the one-variable simple-root lifting argument to z. This produces compatible lifts to every p-power.

Here is a short proof of the value-set formula. The off-diagonal coincidences f(x)=f(y) are the off-diagonal affine points on x²+xy+y²=1. Its smooth projective completion has p+1 points by parametrizing through (1,0) using the p+1 rational lines, including the tangent as the parameter for the base point. The line at infinity has 1+χ_p(−3) points. Write n₂,n₃ for the numbers of values with exactly two or three distinct field preimages. There are 2n₂+6n₃ off-diagonal ordered coincidences. The conic's diagonal points are precisely the simple critical points of f, one per two-preimage value: a double root a forces the other root −2a, and a triple root is impossible. Thus 3n₂+6n₃=p−χ_p(−3), whereas p−|im f|=n₂+2n₃. This proves the formula. The classical general cubic image formula is also recorded in Chapter 4, §4.1 of the reference below.

## The two small primes

At p=3 choose r=0. Both N and j³−j are divisible by 3; the integral polynomial f(z)−c has the simple root z≡0 mod 3. At p=2 take r=0 when j is odd and r=1 when j is even. In each case c−6jr²=8v for an integer v. Substitution z=1+4u yields f(z)=8(u+6u²+8u³). The polynomial u+6u²+8u³−v has the simple root u≡v (mod 2), so the required lifts have z≡1 (mod 4). Arbitrarily many finite prime-power conditions combine via the Chinese remainder theorem in r and z; include 2 in the modulus to retain the parity conditions.

The accompanying Lean module proves the explicit polynomial iteration underlying the lifts. If F(z)−t=qpe and 1−aF'(z)=pb for F=Az³+Bz²+Cz, then z′=z−qpae satisfies F(z′)−t=q p²[e b+(3Az+B)q(ae)²−A p q²(ae)³]. The recurrence preserves z modulo p at each step and the choice at stage k is unchanged modulo p^(k+1). The module proves both small-prime chart identities, the critical-root alternate preimage and necessity at every divisor. It verifies every positive residue test through 320 and the count 94.

## Lean theorems and verification

The core classification is kernel-checked with Lean 4.33.1. The five modules build in the following order. The exact source, commands, compiler outputs and axiom reports are archived with the worker.

| Module | Checked statement | Immutable verification |
|---|---|---|
| `LocalCriterion` | Explicit integral polynomial lifting, both small-prime charts, the finite residue list and its cardinality | `abe2c3c8dbc91cc83932021231172f5716ae906d` under `verification/universal-local-criterion` |
| `FiniteField` | `cubic_square_exists` over every finite field of characteristic different from three. The Lean proof bounds collisions using an explicit conic parametrization and counts fibers by 4k≤k²+4. | `ff1450b9d2d3b574922cd9ae1e5a966083f0af7b` under `verification/all-finite-fields-cubic` |
| `Equivalence` | `integral_prime_powers_iff` for every n,j,p, with the prescribed parity at 2 | `b5f9cba5a6fd46e609f9c905f6c4f34f182b14d8` |
| `AllModuli` | `single_modulus_iff` equates one cubic root test modulo nonzero j to solvability at every positive modulus in the original integer-valued pyramidal coordinates | `2d2fa3bf3c3da5c080ab57be4ded0c5c893bc53e` |
| `Window` | `signed_320` classifies both signs by the 94-element list, and `zero_excluded` treats j=0 | `7ce667f31a25b9df4cbbe15e144f50cb6e519e9f` |

The final three receipts reside in `verification/unbounded-local-criteria/<module>`. The real-place existence, exact classical cubic image cardinality and Chebotarev density argument are given in the written proof. The 641 global exclusions use the separate arithmetic descent ledger under `research/fixed-sum-descent/frontier320`.

## Density and the 8782 audit

The density behavior splits into two cases for every target. If 24n=f(a) for an integer a, every midpoint passes the prime-divisor criterion. If a is odd, every signed midpoint even has an actual odd integral solution given by (a,2j−a,a−2j). Conversely an odd integral solution at j=0 requires f(z)=24n with z odd, so this exactly characterizes the targets with actual solutions on every single signed fiber. When a=8k is a nonzero even root, every place is admissible on every fiber, yet j=0 has no global odd solution: the discriminant is negative, so its unique real root is the even integer a. This gives the elementary infinite target family n=(64k³−k)/3, beginning with n=21 for k=1. Otherwise the monic cubic is irreducible over the rationals; n cannot be zero and the discriminant 4−27(24n)² is negative. The splitting group is S₃ for every such target. The density calculation below therefore applies to all of them.

The earlier worker analysis in `research/frobenian-support/README.md` proves the necessary prime-support restriction and its density consequence. The exact local sufficiency and its formal connection to every original modulus are the additions here.

For n=8782 the polynomial g(X)=X³−X−210768 is irreducible modulo 5 (its image X³−X has residues 0,1,4 there), hence irreducible over the rationals. Its discriminant 4−27·210768² is negative, so its splitting group is S₃. Every unramified prime where g has no root has a 3-cycle as Frobenius, and conversely. Consequently the excluded primes have density 1/3 among primes. Their reciprocal sum diverges by partial summation. Avoiding finitely many such primes has integer density equal to the product of (1−1/p) over those primes; the product tends to zero. Hence the set of locally admissible signed midpoints has natural density zero, although it contains all powers of 2. This density is for the one-dimensional parameter j.

For 8782 and 1≤j≤1,000,000, exactly 253,804 j are admissible at every place. Of the 78,498 primes in this range, 26,174 are forbidden divisors. Through 320 there are exactly 94 positive admissible midpoints. The independent all-height integral exclusions on [−320,320] therefore include exactly **188 signed fibers** with the required local integral points at every place but no global odd integral point. The remaining 453, including j=0, have an original congruence obstruction. These are signed parameters without any assertion of nonisomorphism among the curves.

Run `python3 census.py --n 8782 --bound 1000000`. Over the three-dimensional algebra F_p[X]/(g), the determinant of multiplication by X^p−X vanishes precisely when g has a linear factor. The code obtains the three coefficients by repeated squaring modulo g and computes the determinant over the integers modulo p. It also verifies the determinant test directly against all residues for primes through 2,000. This works at ramified primes as well. The finite counts are independently reproduced using integer-safe modular arithmetic in JavaScript.

## References

- [Cubic image cardinalities, chapter 4](https://escholarship.org/content/qt4609q45h/qt4609q45h_noSplash_fe49c78df1e8c9fed31d7e9289eb0fd9.pdf#page=100)
- [Peter Stevenhagen and Hendrik Lenstra, *Chebotarëv and his density theorem*](https://websites.math.leidenuniv.nl/algebra/chebotarev.pdf)
- [Hensel's lemma over the p-adic integers in mathlib](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/Padics/Hensel.html)
