# A sharper integer Selberg bound excludes a larger balanced P4 window

December 8, 2026. Independent W47 lane. This is a written deduction from the existing P4 argument, not independent verification of its analytic estimates, a Lean proof, or a registered solution.

Retain all the original small eligible offset, fixed reduced prime-root progression, private squarefree residual, deep globally nonaxis competing geometry, and positive-proportion quantifiers of 495d1eb69a7fd1d22e555d27e59646f4e58deb51 and bb3c5c08704ee3f8fce21ab84afb5b6793e6a2b1. With no additional distribution assumption, the two earlier guarantees improve as follows (possibly on different sets of prime roots):

- Omega(r) <= 4, P^-(r) > X^.09, P^+(r) > X^.5014 (previous .501).
- Omega(r) <= 4, P^-(r) > X^.103, P^+(r) > X^.50022 (previous .50016).

## Improved analytic scalar inequality

Use exactly the earlier CDF normalization H(x)=sigma_2(2x), C=exp(-2 gamma)/2, H(x)=C x^2 on [0,1]. The dimension-two delay equation is x H'(x)=2(H(x)-H(x-1)), with H nonnegative and nondecreasing. For x>=1 it implies

  (H(x)/x^2)' = -2 H(x-1)/x^3 <= 0.

Consequently H(y)<=C y^2 for all y>=0. Integrating the derivative from 1 to x and using that bound in the negative term gives

  H(x)/x^2 >= C [1 - 2 integral_1^x (u-1)^2/u^3 du],

or

  H(x) >= C [4 x^2 - 2 x^2 log(x) - 4 x + 1].

This lower bound is an equality for 1<=x<=2. It remains a valid lower bound for x>2; unlike the earlier bound using monotonicity alone at x=2, it captures much of the growth up to x≈2.77. We only use it at two positive points in (2,3), not as a globally increasing polynomial-logarithmic approximation.

Set B=.9999, ell=1.99999-3 beta, x=(B-beta)/(2a). Every p in the balanced interval J=[X^ell,X^beta] has sigma_2((B-log_X p)/a)>=H(x), by monotonicity of the actual CDF. Put L(x)=4x^2-2x^2 log(x)-4x+1. By the prior exp(gamma)<1.8 bound, the high-prime normalized coefficient is at most 3.6/(a L(x)). Both L(x) are positive, and the entire interval J lies in the original high-prime subtraction region. No extension of the sieve's level or modulus budget is needed.

The prior lower weighted total, normalized by MV, is W0=(f_lower-.0005)(4-T). The positive weight of the balanced four-factor survivors is at most one quarter of the sum of the individual high-prime counts, since each has four distinct factors in J and original Richert weight <1. This and the earlier error allowance give

  bad weight/(MV) <= [3.6/(a L(x))+.001] (beta-ell)/(4 ell)+.0001.

The remaining .0001 reserved for squareful removal is unchanged. The exact rational verifier bounds log(x) above using the first 40 positive atanh series terms and a geometric upper tail, hence bounds L(x) below. It verifies strict W0-[3.6/(a L(x))+.001](beta-ell)/(4 ell)>.0002 in both rows. Conservative six-decimal lower bounds on these margins before the two .0001 allowances are .001002 and .000267. The exact comparisons are BigInt rational; decimal display rounding is not used to decide them.

The same normalized second moment, fixed progression, squarefree/privacy exclusions, and four-index matching transfer of the preceding written proofs therefore survive with new positive constants. Any surviving residual having <=3 factors already exceeds each largest-factor target since log_X r>1.99999. A surviving four-factor residual necessarily has one factor beyond beta, and the complementary three-factor product is bounded by (4+o(1))X^(2-beta).

Source: 77c32e711ed3156968379dcab0a3dd65876a4d26; executed scalar receipt: ef99848d39ab76b8eee972342e00b77f6bf0937c. This does not prove unconditional P3, primality at a prescribed root, or the unrestricted root/H1/H2. The earlier analytic lower and joint upper sieve estimates are inherited, not independently established by this scalar verification.
