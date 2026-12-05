# A seventh-root-of-unity obstruction for nearly perfect Sidon rulers

Let K be prime with K ≡ 3 or 5 modulo 7, and put M = K(K−1)+1. For an integer Sidon ruler of K marks and diameter below M, divide the nonzero residues into pairs {d,M−d}. Let r count the pairs that contain two positive differences. Exactly r other pairs contain none. For every fixed R, the proportion of such primes K at which any ruler has r ≤ R tends to zero. This also holds after restricting K to 1 modulo 3, where the third-root-of-unity test at modulus M is unavailable.

Take a primitive seventh root ζ, put t = ζ+ζ⁻¹ and x = Σₐ ζᵃ. Since 7 divides M, the directed-difference count gives

    x·conj(x) = K−1+β.

Here β is the sum of ζᵈ+ζ⁻ᵈ for the r doubled pairs minus the same sum for the r missing pairs. The four possible summands are 2, t, t²−2, and 1−t−t². The polynomial of t is F(T)=T³+T²−2T−1. For r ≤ R this gives a fixed finite list of possible β in ℤ[t]. The following argument treats each β on that list.

In fact β ≠ 1 for every balanced profile. Reduction modulo 7 with t↦2 is a ring map since F(2)=7. Every one of the four weights maps to 2, and the number of added and subtracted weights is equal. Thus β maps to zero.

Suppose β ≠ 1. Choose an auxiliary prime ℓ ≡ −1 modulo 7, omitting the finitely many primes dividing the nonzero integer norm of β−1 and the primes 2, 3 and 7. Over the field of ℓ² elements, a primitive seventh root z has z^ℓ=z⁻¹ and z is outside the prime field. Thus t₀=z+z⁻¹ is in the prime field and is a simple root of F. Lift t₀ to a root T of F modulo ℓ² by Hensel's lemma. In particular β(T) differs from 1 modulo ℓ.

In the free rank-two algebra S=(ℤ/ℓ²)[Z]/(Z²−TZ+1), conjugation sends Z to Z⁻¹. The identity Φ₇(Z)=Z³F(Z+Z⁻¹) shows that ζ↦Z induces a ring map. Modulo ℓ this algebra is the field of ℓ² elements. If x·conj(x) specializes to a multiple of ℓ, both factors therefore have zero reduction and lie in ℓS. Their product vanishes in S. A rational integer multiple of ℓ that is nonzero modulo ℓ² stays nonzero in S by freeness. Such a value for K−1+β(T) is impossible.

Among units modulo ℓ² there are exactly ℓ−1 classes in which K−1+β(T) is divisible by ℓ exactly once. They occupy proportion 1/ℓ. For any finite set of eligible auxiliary primes, the Chinese remainder theorem and the prime number theorem in fixed arithmetic progressions bound the relative upper density of possible K by the product of (1−1/ℓ). This applies within either fixed unit class modulo 7, and within either compatible prime class modulo 21. The reciprocal primes ℓ ≡ −1 modulo 7 have divergent sum, so the product tends to zero. A finite union over β proves the assertion.

The statement is nonvacuous. Singer's cyclic difference set of K+1 marks modulo K²+K+1 has a pair of adjacent gaps whose sum is at least 2K+1, by averaging. Deleting their common mark and cutting at the merged gap gives a K-mark ruler of diameter at most K²−K. The theorem forces defects at the specified incidence modulus. It does not bound the length of the largest unused arc or settle the asymptotic Sidon error.

The verifier checks both sides of the character identity in the integral basis of the real cubic field, the auxiliary congruence counts and their quadratic norm obstruction. Its finite checks supplement the prime-density argument.

## Removing the restriction on prime cardinalities

For each fixed nonnegative R, the prime cardinalities K at which some K-mark integer Sidon ruler of diameter less than K(K−1)+1 has at most R doubled antipodal classes have relative density zero among all primes. For each prime K at least one ruler meets the diameter condition. The exceptional cardinalities also have natural density zero in all positive integers, with existence of such a ruler left open for arbitrary composite K.

Fix a prime p ≡ 1 modulo 6. There are exactly two roots of X²−X+1 modulo p. They are the elements of order six in the cyclic group of units. For K in either class, take a primitive pth root ζ. The same directed-difference count gives x·conj(x)=K−1+β, where bounded r leaves only finitely many β in ℤ[ζ+ζ⁻¹]. Sending ζ to 1 modulo p kills every balanced sum of weights. Consequently β−1 has nonzero integer norm, for every possible β.

For each auxiliary prime ℓ ≡ −1 modulo p, omit the finitely many dividing p or this norm. The primitive pth roots in the quadratic extension of the field of ℓ elements occur in conjugate pairs z,z⁻¹. Their traces z+z⁻¹ are distinct simple roots of the real cyclotomic polynomial Ψₚ, characterized by Φₚ(Z)=Z^((p−1)/2) Ψₚ(Z+Z⁻¹). Choose one trace and lift it modulo ℓ². The free quadratic algebra argument above then excludes a fraction 1/ℓ of the unit classes for K modulo ℓ². It excludes (ℓ−1)/ℓ² of all classes if K ranges over integers. These exclusions hold even after specifying K modulo p. Divergence of the reciprocal primes in the class −1 modulo p therefore gives density zero in each of the two fixed classes, for every fixed p and R.

Finally choose any finite collection P of primes p ≡ 1 modulo 6. Cardinalities where p divides K²−K+1 for at least one p in P and where a bounded-defect ruler exists form a finite union of zero-density sets. The primes K avoiding all these divisors have relative density exactly the product over P of (1−2/(p−1)), by the prime number theorem in fixed arithmetic progressions. For all integers the corresponding product is (1−2/p) over P. Both products tend to zero as P increases, by divergence of the reciprocal primes congruent to 1 modulo 6. This justifies the passage from finitely many fixed moduli to all prime sizes.

The result allows the defect count to grow arbitrarily slowly. It neither rules out a large unused arc nor establishes a subpolynomial error for the extremal size of a Sidon set.
