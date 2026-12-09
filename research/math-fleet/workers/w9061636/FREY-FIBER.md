# Smoothness of the Frey sextic at the signed solution

For the proposed signature take t=−X⁵/Y³. The defining polynomial of the genus-two pencil is f=5u⁶−12u⁵+10tu³+t². The exact equality X⁵+Y³=Zᵖ together with XYZ≠0 excludes t=0 and t=1.

Write h=u³−2u²+t and g=u²−u−1. Direct expansion gives f′=30u²h, f+4u⁴g=h(h+8u³+4u²), and h=t−1+(u−1)g. At any common zero of f and its derivative over a field of characteristic prime to 30, u=0 forces t=0. Otherwise h=0 forces g=0, hence t=1. In particular the ground-field polynomial at a genuine signed solution is separable, including after scalar extension to an algebraic closure.

These identities also calculate the resultant. Since h is monic and ∏ roots(h)=−t, evaluating f at its roots yields Res(h,f)=−64t⁴(t−1)². The factor u² in f′ supplies t⁴; the factor 30 supplies 30⁶. The sextic discriminant is therefore 2¹²·3⁶·5⁵·t⁸(t−1)². The Lean module targets the geometric-root argument and the signed-parameter corollary. The resultant calculation is recorded separately as a mathematical derivation.

Jaswal's proof next needs good/bad reduction analysis and the residual Galois representation. Separability supplies the smooth-fiber prerequisite. [Primary paper](https://manvirjaswal.github.io/papers/x5-y3-zp/jaswal-x5y3zp.pdf)
