# Irreducibility of the explicit real-multiplication correspondence

Let K have characteristic zero, let r²=5, and let A be nonzero. On the actual Frey curve write

f(s)=s⁶+10As³+12Bs+5A²,  v²=f(s).

The correspondence polynomial in z is

F(z)=4s²z²+bz+c,

with b=−(r+1)v+(r−3)s³+(r+5)A and c=(r−1)sv+(r−1)s⁴+(3r+5)As.

Its discriminant is D=D0+D1 v, where

D0=(36−20r)s⁶+(−40−24r)As³+(72+24r)Bs+(60+20r)A²,

D1=(12−12r)s³−(20+12r)A.

Exact BigInt arithmetic in Z[r]/(r²−5)[A,B,s] gives D0²−D1²f(s)=16s²G(s), with

G(s)=8(19−9r)s¹⁰+160(r−3)As⁷+48(3r−13)Bs⁵−640A²s⁴−480(3+r)ABs²−320(5+2r)A³s+72(7+3r)B².

The attached coefficient certificate has an empty residual. This verification is symbolic arithmetic outside Lean.

The coefficient pattern proves that G is not a square polynomial. A hypothetical square has a degree-five root. Its zero coefficients at degrees9,8,6 successively force the root coefficients at degrees4,3,1 to vanish. Its degree-one coefficient must then vanish. The displayed coefficient −320(5+2r)A³ is nonzero because A≠0 and r²=5 in characteristic zero.

The same argument can be applied directly to the degree-twelve polynomial16s²G. A hypothetical degree-six square root has coefficient0 equal to zero. Its zero coefficients11,10,8 force coefficients5,4,2 to vanish. Its square therefore has coefficient3 equal to zero, contradicting −5120(5+2r)A³.

A square in the Frey function field would give a square discriminant norm in K(s), by clearing the original quadratic-coordinate denominators and applying the actual QuadraticAlgebra norm. Integral closedness of K[s] then gives a polynomial square, contradicting the coefficient argument. Thus the correspondence quadratic is irreducible for A≠0.

For the registered curve A=5k equals the original nonzero X. The argument applies to the actual target parameter. Native formalization of the coefficient obstruction, fraction-square reflection, and quadratic irreducibility remains in progress.
