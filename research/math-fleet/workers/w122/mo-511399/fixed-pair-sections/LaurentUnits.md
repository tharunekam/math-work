# All positive sections of pole order one reduce to a symmetric integer pair

Let positive integers a<b and u<v specify a two-mark family. Put d in the squareclass of (1+au)(1+bu)(1+av)(1+bv). On the product quotient write s²=d(1+uc)(1+vc). Assume a genuine Pell family, so the two places at infinity are distinct, conjugate, and support infinitely many integral specializations. The preceding descent in this directory puts every persistent positive section x on this quotient, with poles only at those places. Write h>0 for their common order.

**Theorem.** If h=1, a positive section is either the regular input (c−a−b)/(ab), or there exist positive integers A<B such that (1+A²)(1+AB)(1+B²) is a square. More precisely, the second possibility forces u/a=v/b=r/s₀ in lowest terms, rs₀ square, A=√(rs₀) a/s₀ and B=√(rs₀) b/s₀. When both prescribed squareclasses are trivial, the second possibility is impossible for every choice of parameters. In all pole orders, if both 1+ax and 1+bx have even zeros away from the two poles, every positive section of pole order at least three already belongs to Q(c).

## The two-branch Laurent pencil

At every finite c, an odd zero of 1+ax requires c=a by the original square identity, and an odd zero of 1+bx requires c=b. Neither positive fiber is a branch locus of c. If h=1 and 1+ax has any odd zero, both points above c=a must be its only zeros: its zero divisor has degree two. Hence (1+ax)/(c−a) is constant. The same reasoning applies at b. The resulting affine positive x is the regular input, by the universal affine argument in ProductRanks.md.

In the remaining case the divisors of 1+ax and 1+bx outside the poles are even. The orders of the original square at the poles give odd h. Their product has even divisor, hence is a constant times a square on the genus-zero product conic (over Q it has a rational point whenever the family is populated). Consequently 1+cx is a nonzero rational constant times a square there. For the next Laurent expansion it suffices to extend constants to the algebraic closure.

Take a coordinate z vanishing and blowing up at the two poles, with

    c=c₀+ℓ(z+1/z),   c₀=−(u+v)/(2uv),   ℓ=(v−u)/(4uv)>0.

Indeed c₀±2ℓ=−1/u,−1/v. The equation (1+ax)(1+bx)=constant times a square factors over the algebraic closure as a unit equation: if x₀=−(a+b)/(2ab), j=(b−a)/(4ab), then (x−x₀)²−4j² is a square in that field. Both factors x−x₀±√((x−x₀)²−4j²) are Laurent polynomials, and their product is the nonzero constant 4j². Each is a monomial, so

    x=x₀+q z^h+q′ z^(−h),   qq′=j².

For h≥3 write 1+cx as a Laurent square after adjoining a constant. The square root has outer exponents ±m where m=(h+1)/2<h. At the top end its coefficient at z⁰ is √(ℓq) A_m up to sign; at the bottom the same coefficient is √(ℓq′) A_m up to sign. Here A_m is the m-th Taylor coefficient of √(1+(c₀/ℓ)z+z²) at zero with constant term one. Terms involving x₀ or the additive one enter after this coefficient. Since c₀/ℓ<−2, the first two nonconstant A_i are negative. Convolution at each higher i gives A_i=−(Σ_{k=1}^{i−1} A_k A_{i−k})/2<0. Thus q=q′=±j. The Laurent expression for x is invariant under z↔1/z and is a polynomial in c over Q.

## The first pole order

Now h=1. There is a rational constant λ and a rational linear function A+pc+ls on the conic with 1+cx=λ(A+pc+ls)², because this square root has only simple poles. Evaluating at c=0 where s=±√d gives A l=0. If l=0, then x is affine and the regular-input classification applies. Otherwise A=0 and λl²d=1. Rescale to obtain

    x=u+v+(uv+P)c+2p₀ s/d,   P=p₀²/d,   p₀=p/l.

Here p₀≠0 in the non-affine case. Over the algebraic closure set Z²=1+uc, W²=1+vc, ZW=s/√d. On the double cover obtained by adjoining Z, every pole order of 1+ax becomes even, since both infinities ramify; all other orders were already even. This double cover is the rational conic vZ²−uW²=v−u. A square root of 1+ax is linear in 1,Z,W because it has at most simple poles at its two infinities. The involution (Z,W)↦(−Z,−W) changes the sign of the root: otherwise it would descend to the original cover, where 1+ax has poles of odd order. The root therefore equals LZ+MW after absorbing a constant. Comparing coefficients gives

    L²+M²=1+a(u+v),
    uL²+vM²=a(uv+P),
    L²M²=a²P.

Elimination gives (aP−auv−u)(aP−auv−v)=0. The same equation holds with b in place of a. Positive distinct a,b and u,v force a(P−uv)=u and b(P−uv)=v. Thus k=u/a=v/b=P−uv, so p₀²=d k(1+kab).

Write k=r/s₀ in lowest terms. Then a=s₀A₀, b=s₀B₀, u=rA₀, v=rB₀. Using the specified squareclass of d, the rational square condition above becomes

    rs₀ (1+rs₀ A₀²)(1+rs₀ A₀ B₀)(1+rs₀ B₀²) = square.

Each of the last three factors is coprime to rs₀, so rs₀ is a square and A=√(rs₀)A₀, B=√(rs₀)B₀ give the claimed integer pair. If both prescribed squareclasses are trivial, d can be taken to be one, and p₀²=k(1+kab) already gives rs₀ and 1+rs₀ A₀ B₀ square. The prescribed square condition at u then forces 1+rs₀ A₀² square, strictly between consecutive squares.

Conversely a symmetric integer pair A,B unconditionally gives two algebraic sections on its product quotient, with u=A,v=B:

    x±=A+B+(1+2AB)c±2√((1+AB)(1+Ac)(1+Bc)).

The radicand is a square on the quotient by the symmetric hypothesis. Both slopes at positive infinity are positive since (√(1+AB)−√(AB))²>0. For integral fibers on which the two prescribed marks occur, the square root is rational and hence integral. Infinitely many such integral fibers require an integral seed for the simultaneous Pell equations, a further condition. Existence of any symmetric positive integer pair is open in this investigation. The companion SymmetricSieve.md treats all B with A in the stated range.
