# Quadratic heights on the switched Pell pencil

Fix a positive odd integer r, h=r² and D=h+1. Put t=s², Z²=Dt+4D−1, Y=sZ, B=(Dt−1)/h and C=(t−1)(t+3)/(4h). For the triple (1,B,C), consider every rational polynomial of total degree at most two in s,Z invariant under (s,Z)↦(−s,−Z). After using the conic equation each has the form x=q+ut+vY. Among these, the only heights giving a square identity and positive values arbitrarily far along a real end of the conic are the constant h and

    x± = ((Z±rs)/2)²−1.

For each fixed polynomial outside this list there are only finitely many positive square inputs along integral specializations, counting only the specializations at which that polynomial is a positive input. These statements concern the specified polynomials. The existence of an input depending on the specialization in another way is open. SwitchedAffine.md and SwitchedFamily.md cover v=0. Below suppose v≠0.

## Odd roots in the torus coordinate

Set E=4D−1, G=Dt+E and work first over an algebraic closure. With w=(Z+√D s)²/E one has t=E(w+1/w−2)/(4D). The invariant conic field is the rational w-line after extending constants. In this coordinate x=Lw+q₀+L′/w, with unequal nonzero L,L′: they are constant multiples of u±v√D. The full conic is obtained by adjoining √w. A square on the full conic has square class 1 or w on the w-line. The three factors 1+x,1+Bx,1+Cx have pole orders 1,2,3 at w=0 and at w=∞. Their product therefore has square class 1. Clearing the powers of w gives three polynomials of degrees 2,4,6 with nonzero constant terms. Their total multiplicity at every finite root is even.

At a shared root of the last two factors one must have B=C, equivalently t=(r±√D)². In K=Q(√D) these t are squares. Because x=−1/B belongs to K and v≠0, Y belongs to K. Thus G(t) must be a square in K. Its norm is N=16r⁶+53r⁴+52r²+16. But

    64N = (32r³+53r)² + 519r²+1024.

For r≥10 the positive difference is less than 2(32r³+53r)+1; for odd r=1,3,5,7,9 direct integer square roots also exclude a square. Thus the last two factors have no common root.

If the quadratic for 1+x has two simple roots, their t-values are distinct. Indeed two different w-values giving the same t are reciprocal, and reciprocal roots would give L′/L=1. A simple root must be shared, hence its t-value is 1 (B=1) or one of −1±2√D (C=1). Both t-values solve the rational quadratic R₁=(1+q+ut)²−v²tG, whose leading term is nonzero because D is nonsquare. Rational conjugation forces the pair −1±2√D. In particular no simple root of 1+x is a root of 1+Bx; the same conclusion about odd multiplicities applies when the quadratic has a repeated root. Every root of the cleared quartic for 1+Bx therefore has even order.

## Recovering the square factors

Write x₀=q+ut. The norm R_B=(1+B x₀)²−v²B²tG is a geometric square polynomial. To see this, if 1+Bx equals a scalar times (J(w)/w)² with J quadratic, multiply by its reciprocal-w conjugate. The product J(w)J(1/w) is reciprocal and is a polynomial in w+1/w. Likewise the norm R₁ is a geometric square polynomial when the first cleared quadratic is repeated.

Let R_B=H² over the algebraic closure. The two factors 1+B x₀±H have degree two, with product v²B²tG. At t=1/D the factor B vanishes, and the two factors have sum 2. Thus one factor receives B² and the other tG. At that t, tG=4; normalizing the second factor to have value 2 there gives

    1+B x₀ = v²B²+tG/4,       x₀=v²B+h(t+4)/4,

because tG−4=(Dt−1)(t+4). In particular u=v²D/h+h/4 and q=h−v²/h.

If the first quadratic were squarefree, its two t-values would be −1±2√D, and at them tG=(2D−1±√D)². The equality x=−1 and conjugation over Q give the same sign choice at the two conjugate t-values. Comparing their √D-coefficients forces v=±2u. But then 4Du²/h−u+h/4=0, which has discriminant 1−4D<0. The first quadratic must be repeated.

Factor (1+x₀)²−R₁=v²tG over the algebraic closure. Its two linear factors are αt and βG in some order, with αβ=v². Thus 2u=α+βD and 2(1+q)=βE. Set W=v²/h. Substituting u=WD+h/4 and q=h−W and multiplying by 2(D−W)E yields

    (4WD+h)(D−W)E−hWE²−4D(D−W)²
       = −D(4W−1)(4DW−5D+1) = 0.

Here D−W≠0 since β≠0. The second root W=(5D−1)/(4D) cannot occur: h=r², gcd(D,5D−1)=1, and the denominator D of the reduced fraction (5D−1)/D would have to be square. The integer D=r²+1 lies strictly between consecutive squares. Hence W=1/4 and v=±r/2, giving precisely the stated x±.

Explicit square roots of the three factors at x± are, in order,

    (Z±rs)/2,       (Y±rB)/2,       ((t−1)Z/r±(t+3)s)/4.

At x=h the three original factors multiply to the square of D s(t+1)/2. For the integral-specialization assertion, the conic has two geometric points at infinity. For v≠0 the product has pole order 12 at each, since u±v√D≠0. A nonconstant affine function of t gives the same pole order and a nonzero positive constant gives order six. If adjoining the square root gives a nontrivial geometric cover it therefore has at least four points at infinity. Siegel's integral-point theorem, applied to the normalized curve after clearing the fixed denominators, gives finiteness. A pure extension of constants has no rational points away from the finite branch or exceptional set. Negative-slope affine functions and nonpositive constants do not give unboundedly many positive inputs on integral s.
