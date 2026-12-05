# The other elliptic fibration and its complete geometric Mordell–Weil lattice

In the equation Y²=(1+x)(1+xt)(1+x(t−1)²), take x as the base parameter and t as the elliptic abscissa. Let P and Q be the points (t,Y)=(0,x+1) and (1,x+1), and put T=(−1/x,0). Then E(C(x))=ZP ⊕ ZQ ⊕ ⟨T⟩, with T of order two. The free lattice has Gram matrix

    [  3/4   −1/4 ]
    [ −1/4    1/2 ].

In particular every geometric section is already defined over Q(x).

Use the same Shioda–Tate and height conventions as GenericRank.md. Both fibrations have the same function field in x,t,Y and their smooth minimal K3 models are isomorphic. In the input fibration over t the root-product determinant is 4·6·2³·4=768. Its torsion has order 4 and the free lattice has determinant 5/12. The discriminant formula gives |disc NS|=768·(5/12)/4²=20. Its geometric Picard number is 20.

Now take a=x²(x+1), b=(x+1)(x−2x²), c=(x+1)x(x−1), d=(x+1)². With U=at and V=aY the monic model is V²=U³+bU²+acU+a²d. Direct computation gives

    Δ = −64x⁷(x+1)⁶(x²+3x+1)²,
    c₄ = 16x²(x+1)²(x²−x+1).

At x=0 and infinity the minimal valuations of Δ and c₄ are (7,2), giving I₁* fibers. At x=−1 they are (6,2), giving an I₀* fiber. At each root of x²+3x+1 there is an I₂ fiber. The ranks of the corresponding root lattices sum to 5+5+4+1+1=16, so the geometric rank is 20−2−16=2.

The I₀* fiber has additive identity component and component group of exponent two, so geometric torsion has exponent two. Besides t=−1/x, the remaining roots solve (t−1)²=−1/x. The rational function −1/x has odd valuation at 0 and hence is not a square in C(x). Thus T is the only nonzero rational two-torsion section. The trivial root lattices have determinant product 4·4·4·2²=256, so the full geometric Mordell–Weil determinant is 20·2²/256=5/16.

Four kills every component group in this fibration. The companion script doubles each of P,Q,P+Q,P−Q twice and computes the monic U-coordinate in lowest terms. Infinity uses the minimal U'=U/x⁴.

| S | Numerator degree of U(4S) | Denominator degree | (4S.O) | h(S) |
| --- | --- | --- | --- | --- |
| P | 12 | 8 | 4 | 3/4 |
| Q | 8 | 4 | 2 | 1/2 |
| P+Q | 12 | 8 | 4 | 3/4 |
| P−Q | 28 | 24 | 12 | 7/4 |

In each case the normalized coordinate has no pole at infinity, so the intersection is half the finite denominator degree. Polarizing gives ⟨P,Q⟩=−1/4. The determinant is exactly 5/16, equal to the full lattice determinant. The basis therefore has index one. This proves that enumerating iP+jQ+eT enumerates every geometric section as i,j range over Z and e over {0,1}. A finite coefficient search covers just its explicitly stated box.

The geometric results in this note use the surface and height theorems of Schütt and Shioda, *Elliptic surfaces*, §§6, 7, 11 and 12. https://arxiv.org/abs/0907.0298
