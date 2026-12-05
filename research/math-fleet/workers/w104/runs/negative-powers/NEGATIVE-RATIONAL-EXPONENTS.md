# Negative rational exponents in even dimension

Let a,b be coprime positive odd integers, D=ab>1, and q=2ᵐ. Suppose b is invertible modulo q²−1 and choose a positive integer d with bd≡−a modulo q²−1. If **q≥32D⁶**, then the power map x↦xᵈ on GF(q²) has a derivative fibre of size at least six. For the permutation case, assume also that a is invertible modulo q²−1. This gives a uniform obstruction as both numerator and denominator vary. It generalizes the [negative integer exponent](ALL-NEGATIVE-EXPONENTS.md) bound, where one of a,b equals one.

Consequently, among all fixed negative rational exponents, only negative powers of two (including reciprocal powers of two) can give four-uniform permutations in arbitrarily large even degrees in which the denominator is invertible. Remove the powers of two in the numerator and denominator first, since output Frobenius and its inverse preserve uniformity. When the remaining odd parts agree, the exponent is a Frobenius rotation of the inverse and has uniformity four in every even dimension. This is a classification within the fixed negative rational exponents. A401119 also includes residues with no short negative rational representative.

## The pair polynomial

Work away from the endpoints x=0,1. Write x=uᵇ, x+1=vᵇ and w=v/u, so x=1/(1+wᵇ). If y=xᵈ+(x+1)ᵈ, then

    yᵇ = w^(−ab)(1+wᵃ)ᵇ(1+wᵇ)ᵃ.

This is unchanged by w↦w⁻¹. Set t=w+w⁻¹. For each odd j≥1 there is a monic binary polynomial Hⱼ of degree (j−1)/2 with wʲ+w⁻ʲ=tHⱼ(t)². Indeed wʲ+w⁻ʲ is a monic degree-j polynomial in t by the Dickson recurrence. Its nonzero roots are ζ+ζ⁻¹ for the distinct inverse pairs of nontrivial j-th roots of unity. Each is double, because (wʲ+1)²/wʲ has a double zero there and w↦t is unramified away from w=1 and the poles. The remaining root at t=0 is simple. The root set is Frobenius-stable, giving Hⱼ over GF(2). In particular H₁=1.

Squaring the displayed expression for yᵇ and substituting these identities gives yᵇ=P(t), where

    P(t)=tʰ Hₐ(t)ᵇ H_b(t)ᵃ,          h=(a+b)/2.

The polynomial is monic of odd degree D=ab. It has exactly one zero of order h. Its other preimages of zero form (a−1)/2 clusters of multiplicity b and (b−1)/2 clusters of multiplicity a. The two nonzero root sets are disjoint by gcd(a,b)=1. Furthermore gcd(h,D)=1 and 1<h<D.

## A Frobenius-invariant orbit of ordered pairs

Work over an algebraic closure k of GF(2). Let G be the geometric monodromy acting on the D roots of P(t)−z. It is transitive because k(t)/k(P(t)) is a connected separable extension. Geometric inertia at z=0 acts transitively on each cluster just described. Its image on the clusters other than the h-cluster is cyclic of order dividing ab. Indeed all corresponding local extensions are tame, of indices a or b (including simple points), and over closed residues they lie in the cyclic tame extension given by adjoining an ab-th root of z. Let J be the kernel of that action. This normal subgroup fixes the complement of the h-cluster pointwise. Its orbits on that cluster have a common size. Their number divides h and the index of J, which divides ab, so it equals one. Thus J is transitive on precisely that cluster, including when h is even.

Choose a G-invariant partition into blocks of the smallest possible size s>1, allowing the one-block partition. The h-cluster is contained in a single block. Indeed, if a block contains both a member of the cluster and a point outside it, J stabilizes the block through that fixed point and hence its entire h-orbit lies in the block. Otherwise the cluster is a union of whole blocks, which would give s|h and s|D, impossible. Since s divides D and h>1 is coprime to D, the containing block B has s>h. The group G_B induced on B by its setwise stabilizer acts primitively: an invariant refinement within B would extend by the G-translates of B to a finer nontrivial block system on the full root set. The induced subgroup J fixes B outside the h-cluster and is transitive on that cluster. Jordan’s theorem now makes G_B doubly transitive. The ordered distinct pairs belonging to a single common block consequently form one G-orbit. [M. W. Liebeck, *Extensions of a theorem of Jordan on primitive permutation groups*, introduction](https://doi.org/10.1017/S1446788700023181).

This orbit of pairs is stable under arithmetic Frobenius. Geometric inertia at the unique pole of the monic polynomial P contains a full D-cycle because D is odd. In the regular cyclic action of that cycle, a block system with blocks of a specified size is uniquely determined by the unique subgroup of that order. Thus there is at most one size-s G-invariant system. An arithmetic normalizer of G must preserve this system and hence preserves its orbit of distinct same-block pairs.

## A triple in the Frobenius coset

In the coset inducing q-Frobenius on the constants of the arithmetic splitting field, let F denote the fixed-root count. Its average is one by geometric transitivity. Its second factorial moment satisfies average F(F−1)≥1. Indeed the stable ordered-pair orbit just proved contributes exactly one to this average, by counting gσ(y)=y on a transitive G-set for a Frobenius representative σ. Any other ordered pairs contribute nonnegatively. In particular average F(F−2)≥0.

At infinity, take Tᴰ=1/z. The D roots V=Tt of TᴰP(V/T)−1 are lifted uniquely by Hensel's lemma from the distinct D-th roots of unity. Coefficientwise q-power fixing T acts on this splitting field and labels the roots by ζ↦ζᑫ. It gives a member of the Frobenius coset with the odd fixed count gcd(D,q−1). If that count equals one it contributes −1 to F(F−2), and some other member must then contribute positively. If it is larger it already exceeds two. Thus the coset always contains an element fixing three distinct roots. Its geometric orbit on ordered triples is stable under arithmetic Frobenius, and the associated triple component descends to a geometrically integral curve over GF(q).

Over closed constants the two-coordinate field on this component is generated by two rational coordinate fields, of degrees at most D−1 over each. Its genus is bounded by (D−2)² using Castelnuovo’s inequality. The three-coordinate field has degree at most D−2 over this two-coordinate field and at most (D−1)(D−2) over its rational third-coordinate field. A second application bounds the triple genus by 2D³. The triple cover has degree at most D(D−1)(D−2), and the original rational degree-D map has at most 2D−2 branch values by Riemann–Hurwitz. Removing these values and 0 and infinity costs fewer than 2D⁴ geometric points. For q≥32D⁶ the Hasse–Weil lower bound q+1−4D³√q exceeds 2D⁴. We obtain three distinct nonzero t∈GF(q) at one common finite nonzero z=P(t). [H. Stichtenoth, *Algebraic Function Fields and Codes*, Theorem 3.11.3, Riemann–Hurwitz, and the Hasse–Weil bound](https://doi.org/10.1007/978-3-540-76878-4).

For each t, the two roots w,w⁻¹ of W²+tW+1=0 lie in GF(q²). They are distinct; none has wᵃ=1 or wᵇ=1 because z≠0. Via x=1/(1+wᵇ) they give the pair x,x+1. Distinct t give disjoint pairs because the b-th power is injective over GF(q²). On all six inputs the actual derivative has b-th power z; it therefore has one common value. This proves the claimed obstruction.

The finite-field check `python3 rational-pair-check.py` verifies the displayed rational-power identity on 81,576 ordered non-endpoint inputs over 108 choices of dimension, numerator and denominator. On all 167 half-field output values with at least three eligible centres, it also verifies six distinct original inputs at a single derivative value. The script independently builds the pair polynomial by the Dickson recurrence and computes the original integer power in the ambient binary field.
