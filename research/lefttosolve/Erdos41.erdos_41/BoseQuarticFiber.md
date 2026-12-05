# The quartic fiber governing the Bose four-point obstruction

Let H(Z)=Z⁴+Z³+Z²+Z. For a common zero s of the three normalized four-point minors, put D=1+s+s²+s³ and let M(s,T) be the denominator-cleared cubic from [BoseFourPointObstruction.md](BoseFourPointObstruction.md). In any field a root of M(s,T) is one of the three expressions

    1,       59641344·s,       50048721·s.                              (1)

This follows either from the direct integer ideal identity for the product of the three values in (1), or from the following description of the relevant quartic fibers. It gives a choice among three small formulas alongside the [single optimal degree-three formula](BoseUniversalRootMinimumDegree.md).

## The divided-difference identity

The denominator in the substitution cancels polynomially. For nonzero Z,

    Z³ M(s,s/Z)=s³ [Z³+(1+s)Z²+(1+s+s²)Z+D],
    (Z−s)[Z³+(1+s)Z²+(1+s+s²)Z+D]=H(Z)−H(s).

In particular M(s,1)=H′(s)=1+2s+3s²+4s³. The exact integer identity in [BoseFiberIdentity.lean](finite-packing/BoseFiberIdentity.lean) places 102543251 H′ in (F₀,F₁,F₂) over ℤ[S], with multiplier degrees 143,55,164. Thus either H′(s)=0 and 1 is the desired root, or 102543251 vanishes in the field.

In the second case the relation for this integer in [BoseFourPointLinearRoots.lean](finite-packing/BoseFourPointLinearRoots.lean) implies H(s)+40450634=0. Indeed the product of the three parameter factors appearing there reduces coefficientwise modulo 102543251 to S⁴+S³+S²+S+40450634. The same fiber contains the two distinct invertible base-field points

    Z₁=56099857,           Z₂=23355795.

Their H-values are both 62092617≡−40450634 (mod 102543251), and their inverses are 50048721 and 59641344, respectively. The difference Z₁−Z₂ is a unit modulo 102543251 as well. At least one of the two points thus differs from s. The divided-difference identity puts its ratio s/Z on M(s,T)=0. This proves (1) without any primality or finite-field-size premise. The same source gives the direct product identity with multiplier degrees 152,67,173.

## Exactly two affine integer selectors suffice

For a fixed finite list of integer polynomials G_j(S), call it a selector family if for every field and every common zero s at least one M(s,G_j(s)) vanishes. Define the integer

    e=3184719376504392585315409225.

It is 1 modulo 102543251 and 0 modulo the other three pairwise-coprime integer factors 7,13,518296420223235061 in the existing constant Bézout identity. A two-member affine selector family is

    G₁(s)=1+e(59641344 s−1),         G₂(s)=1+e(50048721 s−1).

When 102543251 vanishes in the field, these evaluate to the two fiber ratios; otherwise one of the other factors vanishes and both equal 1. By [the degree lower bound](BoseUniversalRootMinimumDegree.md), no single affine integer polynomial meets the selector condition. No finite family of constant integer polynomials suffices either: at the quadratic parameter in characteristic 102543251, all three possible roots have a nonzero coefficient of S and hence lie outside the prime field. These statements are about the three common-minor equations, including their geometric points, and require no actual degree-three log-line realization.
