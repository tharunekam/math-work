# Affine heights on the switched pencil

For the unbounded switched family set h=r² with r a positive integer and t=s². Write B=((h+1)t−1)/h and C=(t−1)(t+3)/(4h). The conic field is Q(t)(√t,√((h+1)t+4h+3)). There is no affine input x=Kt+z, K,z rational and K>0, for which (1+x)(1+Bx)(1+Cx) is a square in this field. The claim concerns affine functions of t. The neighboring sections also involve the other conic coordinate.

Write E=−(4h+3)/(h+1). For this even-degree product its squarefree polynomial part has support contained in {0,E} by the four square classes of the biquadratic extension. The zero T of 1+x is rational. If T is outside {0,E}, it must also be a root of 1+Bx or 1+Cx, so B(T)=1 or C(T)=1. The first gives T=1. The latter equation has roots −1±2√(h+1), irrational since h=r². Thus T is 1,0 or E.

If 1+Bx and 1+Cx share a root, then B=C there and its conjugate is also shared. The equation for these roots is t²−(4h+2)t+1=0. Its discriminant is 16h(h+1), nonsquare. Reducing h+((h+1)t−1)(Kt+z) modulo that quadratic yields z=h−(h+1)K and h(3h+4)K+h(h+1)=0. This forces negative K.

Now assume there is no shared root. If 1+Bx has two distinct roots, each must be 0, E or T. At T=0 or E one has B(T)≠1, so T cannot be a root of 1+Bx. There is only one remaining position for its two distinct roots. At T=1 it has a root there and its other root is 0 or E. At either of these earlier positions B is negative and therefore x=−1/B is positive; but x(1)=−1. This forces negative slope again.

Finally suppose 1+Bx has a repeated root. At T=1 its multiplicity in the total product is odd, since C(1)=0. Let b₀=B(T) and b₁=(h+1)/h. In the shifted coordinate y=t−T the quadratic is b₁ K y²+(b₀K−b₁)y+1−b₀. The discriminant equation is quadratic in K, with its own discriminant 16b₁²(1−b₀). At T=0 this would require (h+1)/h to be a rational square, impossible. At T=E, neither the repeated quadratic nor 1+Cx contributes odd multiplicity at E: C(E)≠1 by the irrational roots above. The total degree is even and 1+x contributes a simple zero at E, so there must also be an odd zero at 0. This forces 1+C(0)x(0)=0 and x(0)=4h/3. Together with x(E)=−1 this yields K=(h+1)/3. At this value the discriminant of the quadratic in y is b₁²(16h²−4h+1)/9>0, contradicting the repeated root. This exhausts the cases.

SwitchedFamily.md separately identifies the only constant positive section as x=M.
