# Six solutions for negative odd offsets outside the Mersenne family

Let q = 2^m. Fix an odd h > 1 such that h+1 is not a power of two. For every sufficiently large m, the derivative at difference one of x ↦ x^(q−h) on GF(q²) has a fibre containing at least six points. This applies to both parities of m, including offsets for which h−1 is a power of two. An explicit sufficient bound is q ≥ [9(h−1)(h+2a)]⁴, where a is the odd part of h−1. For h=1 the fibre at zero already has at least q−2 inputs, because every nonzero ground-field element has (q−1)st power one.

This is an ordinary proof concerning the conjecture on four-uniform power permutations. The general curve and ramification argument has not been formalized in Lean.

## The two relative-trace-one pairs

Write h+1=sb with s a power of 2, b>1 odd, and h−1=2^ℓ a with a odd. Put K=GF(q), L=GF(q²), and define P_b by P_b(x²+x)=x^b+(x+1)^b. For x^q=x+1 and T=x²+x the required derivative is P_b(T)^s/T^h. With X=1/T it becomes

    f(X) = X^k R(X)^s,  R(X)=X^((b−1)/2)P_b(1/X),
    k = s(b+1)/2−1,     deg f=h.

The polynomial P_b is monic of degree (b−1)/2 with constant coefficient one. Its roots are simple and nonzero: before folding x ↦ x²+x they correspond to the nonidentity bth roots of unity through (x+1)/x. Thus R is monic with constant coefficient one. The unique odd-multiplicity point above f=0 is X=0, of index k; all remaining points there have ramification index and different exponent s, since f'=X^(k−1)R^s. All finite branching is above zero, and infinity is totally and tamely ramified of index h. Notice k>s−1, k odd, and 2k=h+s−1>h.

The polynomial f is nonexceptional over F₂. Use the classification of odd-degree indecomposable exceptional polynomials in characteristic two (the coprime-degree monomial and Dickson classification cited in the positive-offset manuscripts). Suppose otherwise and decompose into exceptional indecomposables over F₂. An outer monomial has an odd index at its finite branch value, incompatible with the pure 2-power indices s above zero. An outer Dickson factor has a unique simple centre and double points in its finite branch fibre; its different exponent at each double point is two. For s≥4 the inner local degree at a preimage of a double point would be s/2, which is even. Its different exponent is at least s/2, and composition gives at least 3s/2, contradicting the exact exponent s.

For s=2, the inner map is unramified above the outer double points. Its finite branching can only lie over the simple centre, where the special fibre again has one point of odd index k, possible double points, and no simple points. A simple point would have been simple in the original zero fibre. Peel off successive Dickson factors as long as double points remain; an odd monomial is still impossible at each such stage. The remaining map with no double point in its special fibre must be a scalar multiple of X^k plus a constant. Thus every exponent occurring in f would be a multiple of k. But R has positive degree (b−1)/2 < k, constant coefficient one, and gcd(s,k)=1. Any nonconstant term of R^s violates this divisibility after multiplication by X^k. This proves the assertion. The exceptional-polynomial component criterion now gives a geometrically integral off-diagonal component C of f(X₁)=f(X₂) defined over F₂, of degree at most h−1.

Work geometrically over an algebraically closed constant field of characteristic two and let y=f(X). The sheets above y=0 coming from X=0 form a cluster of k elements in the tame local field with uniformizer t=y^(1/k). On these sheets 1/X_i=c_i/t+O(1) with pairwise distinct nonzero c_i. The ordered pairs corresponding to C form a transitive geometric monodromy orbit and each coordinate projection has uniform marginals on the h sheets. Since 2k>h, the orbit contains a pair with both coordinates in this cluster. At the corresponding place the pair field embeds in the tame local field. All three nonzero binary combinations of the two reciprocals there have a simple pole. Consequently the two Artin–Schreier equations

    U_i²+U_i=1/X_i+η,   i=1,2,

are independent over the geometric pair field. Their joint cover is geometrically integral for all constant twists η.

## The ramification bound for the complete trace cover

Take the normal closure of the trace-polynomial cover and all its reciprocal Artin–Schreier lifts. It branches only at 0 and ∞. At ∞ all reciprocals are integral, and the geometric inertia is tame of order h. At 0 its largest upper ramification break is at most one. We give the local calculation because a base change by an arbitrary wild extension would not preserve the pole calculation just used.

At a nonzero root of R use local parameter z and write y=A z^s+B z^(s+1)+⋯ with A,B nonzero (the derivative valuation is s). Over the residue-algebraically-closed complete field, set w=z^(1/(s−1)). For the other branches z' at this point substitute z'=z+w^s W in the equation, subtract the value at z, and divide by w^(s²). The reduction is A W^s+B W with s simple roots. Hensel lifting puts every conjugate z' in the w-field. The corresponding (s−1)st roots of z' also belong to this field by tame extraction on principal units. Its degree over the y-field is s(s−1), and it is Galois. For a nonidentity wild automorphism the leading difference z'−z has order s in w, so w'−w has order two. Its second lower ramification group is trivial. The wild group is elementary abelian, the positive upper break over the y-field is 1/(s−1), and every nonzero Artin–Schreier character over the tame subfield has simple polar part.

The tame cluster gives a cyclic extension of degree k. Pass to the common tame field with parameter y^(1/N), N=lcm(k,s−1). The normal closures of the wild clusters are elementary abelian there, generated by characters of pole order at most N/(s−1). The lifts of the reciprocals of the tame sheets have pole order N/k there. The reciprocals on every other sheet are integral and split locally after adjoining the sheet. Sums of these characters cannot increase their maximum pole order. Descending the tame extension divides positive upper breaks by N. This proves the bound, including the case s=2.

## Adding the third pair

For z in K, the exponent restricts away from 0,1 to 1−h. Write Z=z^(2^ℓ). The ground-field equation is the rational cover

    H₋ₐ(Z) = Z^(−a)+(Z+1)^(−a) = y.

Its poles at 0 and 1 have odd order a, so its geometric Galois closure has tame inertia of order a at y=∞. Since gcd(a,h)=1, the intersection with the full normal trace cover is unramified at infinity. Its only possible branch point is zero, with largest upper break at most one.

For completeness, if such a common Galois cover has degree d and inertia order e at zero, the different bound from the upper filtration is at most 2(e−1). Riemann–Hurwitz gives 2g−2 ≤ −2d/e. Hence d=e, g=0, and equality forces inertia to be entirely wild with trivial second ramification group. In particular any nontrivial common extension is elementary abelian. Every quadratic subextension then has an equation W²+W=c/y for a nonzero constant c, since its only pole, in reduced form, is simple at zero.

When a>1, H₋ₐ has a finite simple zero with Z≠0,1: take (Z+1)/Z a nonidentity ath root of unity. At that place c/H₋ₐ has a simple pole. Therefore the single-root field of H₋ₐ contains no such quadratic subextension, and its intersection with the full normal trace field is trivial. As the latter is Galois, the single-root field is linearly disjoint from it, and adjoining the ground equation preserves geometric integrality.

When a=1 the ground equation is Z²+Z=1/y. Use the place where both trace sheets are in the tame cluster. In the tame local field, the two reciprocal characters have at most simple poles, while 1/y has pole order k, odd and greater than one. No sum of those characters represents 1/y modulo Artin–Schreier coboundaries. This proves independence of all three equations directly.

## Specialization and an effective threshold

Take η∈K of absolute trace one. On the joint curve use coordinates X₁,X₂,U₁,U₂,Z. The component equation for C, the two cleared lift equations, and the cleared equation f(X₁)[Z(Z+1)]^a=Z^a+(Z+1)^a have degrees at most h−1, 3, 3, and h+2a. The projective closure of the generic joint component thus has degree at most δ=9(h−1)(h+2a) by Bézout; its normalization has genus at most (δ−1)(δ−2)/2. Remove infinity, the five hyperplanes X₁=0, X₂=0, X₁=X₂, Z=0, Z=1, and the locus f(X₁)=0. None contains the curve. Counting branches with multiplicity costs at most (h+6)δ places. The Hasse–Weil bound q+1−(δ−1)(δ−2)√q exceeds that cost whenever q≥δ⁴. All estimates are uniform in η.

At the resulting rational point choose w∈L with w²+w=η. Then w^q=w+1. The two pairs x_i=U_i+w and x_i+1 lie outside K, have different folded tags 1/X_i and give the common output y. The inverse 2^ℓ-Frobenius image of Z in K and its translate by one give a third pair with this output. These six inputs are distinct. This completes the proof.

The family with h+1 a power of two and h>1 requires separate analysis, since the trace polynomial becomes a monomial. No assertion concerning all such offsets is used here.

### References

* Michael E. Zieve, “Exceptional polynomials,” in the Handbook of Finite Fields, §8.4, especially the coprime-degree classification and the off-diagonal component criterion.
* Jean-Pierre Serre, Local Fields, chapter IV, for upper numbering, tame base change and the compatibility with quotients.
* The earlier [two-odd-coefficient manuscript](../variable-positive/TWO-ODD-COEFFICIENTS.md) gives the related Dickson peeling argument for a positive exponent.
