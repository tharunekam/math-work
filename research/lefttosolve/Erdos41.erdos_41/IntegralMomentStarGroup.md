# Exact integral group of the moment-star equations

Let K=F_(p^n), ℓ≥3 divide q−1, p>ℓ, and h=ℓ−1. Consider just the affine equations ℓ f(x)=Σ_(ζ∈μ_ℓ)f(x+aζ) for x∈K, a≠0. Form the following finite collection D of digit vectors, including the all-zero vector. A vector (d₀,…,d_(n−1)) with 0≤d_i<p belongs to D precisely when its multiset consisting of d_i copies of p^i mod ℓ has no nonempty zero-sum submultiset in ℤ/ℓℤ. The universal integral abelian star group is

    ℤ ⊕ (ℤ/pℤ)^(|D|−1).

This is an exact formula at every such q. In particular:

- When p≡1 mod ℓ, |D|=binom(n+h,h).
- When p≡−1 mod ℓ, n is even and |D|=2 binom(n/2+h,h)−1.
- The star group has its physical h-moment group ℤ⊕(K,+)^h exactly for n=1 and for n=2 with p≡−1 mod ℓ. For n≥3 a mixed-digit star function always survives. Thus [sparse real star rigidity](SparseMomentStarThreshold.md) can coexist with many extra integral torsion coordinates.

## Derivation

After subtracting a constant, split K-valued functions on the full chart into monomials under nonzero parameter dilations. Positive degrees 1,…,q−1 have distinct multiplicative characters. For the translated monomial X^d, its contribution to one star residual is a sum over positive powers e≤d of x^(d−e) a^e binom(d,e)Σ_ζ ζ^e. The last root sum is nonzero exactly for ℓ∣e and binom(d,e) is nonzero exactly for base-p digit subvectors. Distinct powers of x cannot cancel identically since the degree is <q. Equivalently X^d is allowed if and only if there is no such positive e divisible by ℓ. This proves the stated digit criterion in characteristic p, including the constants separately. The dimension over K of the scalar function space is |D|.

A zero-sum-free multiset in the cyclic group of order ℓ has at most ℓ−1 terms: otherwise the first ℓ running partial sums either hit zero or repeat. Hence every admitted function has additive degree at most h on the underlying F_p-vector space. Indeed a monomial's base-p digit sum is its realization as a product of that many Frobenius-linear factors. To find the integral group let M denote the presentation and E its degree-zero subgroup. Any unit leaf coefficient of the star can be moved to zero by a parameter translation. Summing all its dilations around any center gives q e_x−Σ e_z=0, so qE=0. If I is the translation augmentation ideal, E=IM and I^(h+1)M⊂pE by the additive-degree bound and dual separation. Since p≥h+2, (T−1+1)^p=1 for every translation gives pE=I(pE), and the augmentation ideal acts nilpotently on E. The detailed integral argument is in [the general field presentation](UniformMomentFreimanGroup.md). Thus pE=0 and its p-rank is |D|−1.

For residue +1 the digit multiset is allowed exactly when the total digit sum is ≤h. For residue −1 an admissible nonempty multiset must use parity-even positions alone or parity-odd positions alone, and have at most h entries. These give the two closed formulas. In general the physical monomials d=r p^i, 1≤r≤h, are all admitted. To eliminate every mixed d one needs p^i+p^j≡0 mod ℓ for every distinct i,j, as seen by taking just one digit at each of those positions. This condition suffices. It occurs vacuously at n=1 and at n=2 exactly in the residue −1 case. It is impossible at n≥3 since three units cannot be pairwise opposite in ℤ/ℓℤ for ℓ≥3. The h moment components span K^h by distinctness of their linearized powers, so the group-rank condition is also the claimed canonical isomorphism.

Finally the general puncture and random-subchart proofs based on a single affine relation with k other sites apply to this star group itself, after normalizing any one leaf to the unit central coefficient. Here k=ℓ, including the former star center with coefficient −ℓ. In particular if qθ^(2ℓ²+ℓ)/log q→∞ all these specifically classified integral coordinates survive random restriction with high probability.
