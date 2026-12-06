# The complete split class of the Edwards parameter 53/845

The Edwards construction at d=53/845 supplies five nonbranch abscissas on the quotient E given by Y²=Z(Z−265)(Z−4225). Its full rational group has torsion E[2] and free basis

| Generator | Z | Y |
| --- | ---: | ---: |
| G₁ | 4225/16 | 63375/64 |
| G₂ | 169 | 8112 |
| G₃ | 169/4 | 50193/8 |

The other two indicated positive-ordinate points are G₁−G₂−G₃=(4225/441,29744000/9261) and (4225,0)−G₁=(1,1056). The five nonbranch points and the separate integral Edwards-abscissa problem belong to the source construction. The present calculation concerns every rational origin on the quotient in the primitive positive three-coefficient problem. It has **no positive marked input** at any such origin.

The full two-descent uses primes 2,3,5,11,13,53 and gives upper rank three. Directed duplication-height intervals give smallest eigenvalue greater than 0.713 for the three-generator Gram matrix. Good reductions at 7,19,23 have orders 12,28,32. Reduction shows the torsion has order four (the relevant torsion is prime to each reduction characteristic, using the other two orders where needed). The existing exact halving procedure rules out each of the seven nonzero coefficient directions modulo two, including all possible rational torsion summands.

To bound any remaining generating index, let ĥ be the canonical height with ĥ(P)=½ lim 4⁻ʲh(2ʲP). At odd multiplicative primes 3,11,13,53 there is exactly one colliding pair of roots, of depth at most two. After multiplying by four the local common-factor correction in every homogeneous duplication vanishes, by the truncated-valuation doubling formula in the record full-group proof. Equivalently the minimal multiplicative component group has order dividing four. At 5, consider a primitive abscissa x. For v₅(x)≤0 the duplication numerator is a unit after homogenization. If v₅(x)=1, the square-product condition forces v₅(x−265)≥2. If v₅(x)=2 it forces v₅(x−4225)≥3. In these cases v₅(x(2P))≤0 by the duplication formula, and the same follows immediately for v₅(x)≥3. Thus after multiplication by four there is no common factor at 5 either. This argument applies to nontorsion points, for which none of the branch factors vanishes.

At 2 the colliding root difference is 3960 of valuation three. Translating one of the colliding roots to zero gives numerator (X²−AB D²)² with v₂(A)=3 and B odd. For X odd or D even it is odd. Otherwise 2v₂(X)≠3, so its valuation is at most six. The discounted 2-adic common valuation is at most two. On the real identity component the archimedean duplication multiplier is bounded below by (3960/4225)². The abscissa of 4P is at least 4225. Geometric summation gives

    ĥ(P) ≥ [½ log 4225 − ⅓ log(4225/3960) − log 2] / 16
          > 19408108 / 96000000.

Using the three upper diagonal Gram bounds 1.970, 1.277 and 1.761, sphere packing gives index at most 46. For all 13 odd primes through 46, three independent finite elliptic reduction rows exclude every nonzero coefficient direction. The largest auxiliary prime is 1367. The verifier counts each of the 39 finite groups directly and rebuilds the rows. This proves the stated basis is saturated.

For the all-origin test, the inherited rank-three proof has λ>0.713, and the two lattice stages bound all possible free coefficients first by 50, then by 13. Up to overall sign there are 9,842 words; 9,755 are eliminated by the certified log/height comparison. With every torsion translate the remaining words give only three normalized abscissas, namely 13520, 23373 and 223925 (divide the raw Z by gcd(265,4225)=5). The 303 possible integer ratios to a positive origin yield no positive integral input.

Finally, the source is the only full-split rational isomorphism class in its isogeny class. None of the three degree-two quotients has full rational two-torsion: 265·4225 and 4225·3960 are nonsquares and 265·(265−4225)<0. A nonsplit intermediate vertex has only its dual rational degree-two edge, so it cannot lead to a new split vertex along a primitive cyclic chain. A rational odd-prime isogeny from an elliptic curve having full rational two-torsion gives a cyclic isogeny of degree four times that prime elsewhere in the isogeny class (start with an exterior degree-two dual, continue by a different degree-two direction, and compose with the odd kernel). The rational cyclic-isogeny classification leaves only prime three. Frobenius at 23 has trace −8; its characteristic discriminant is 2 modulo 3, excluding a rational three-isogeny. An isogeny may first be divided by multiplication factors to have cyclic kernel, so these checks exhaust the split class.

Run `node verify-edwards-53-845-full-group.mjs`. The calculation reuses the public rank-three Carlson/LLL verifier and two-descent routines. It checks both the positive source points and the unrestricted negative conclusion on the three-coefficient quotient problem.
