# Point counts for the Frey curve at 2

For the primitive signed equation with odd Z, the reduction at 2 used by Jaswal has two equations. At even Y it is w²+(u³+1)w=1. At even X it is w²+u³w=u. In the chart at infinity put v=w/u³ and let the reciprocal of u tend to zero. Both models give v²+v=0 there, contributing the two points v=0,1.

Exact enumeration over F₄ gives 5 and 3 affine points in the two cases, respectively. Over F₁₆ the affine counts are 29 and 31. The complete point counts are therefore (7,31) for even Y and (5,33) for even X, where each pair lists the two successive extension fields of F₄. Newton's degree-two identity for a genus-two characteristic polynomial gives (x²+x+4)² and (x²+4)², respectively. This confirms the finite calculation appearing in Lemma 2.22(a).

The concrete binary tables use t²+t+1 and t⁴+t+1. The Lean inputs demand that all field laws hold for the resulting tables and then count the affine and infinite points by their equations. A subsequent transfer via uniqueness of finite fields makes the counts independent of the coordinate models. The counts address the finite calculation inside the cited local trace argument. Arithmetic-geometric comparison with the actual Frey Galois representation is a separate step.

Source: Manvir Jaswal, *Real multiplication and the generalized Fermat equation x⁵+y³=zᵖ*, Lemma 2.22(a), p. 18. https://manvirjaswal.github.io/papers/x5-y3-zp/jaswal-x5y3zp.pdf#page=18
