# Simultaneous odd multiples at the unit point

For positive integers a<b<c, put C=abc, B=ab+ac+bc, S=a+b+c. The change X=Cx,Y=Cy identifies y²=(1+ax)(1+bx)(1+cx) with Y²=X³+BX²+CSX+C². Let P=(0,C). Finite positive integral x-coordinates of 3P and 5P occur simultaneously on exactly (a,b,c)=(3,8,35), where both equal 1. Positive integral x-coordinates of 3P and 7P never occur simultaneously. The assertions include nonprimitive triples.

## Division-polynomial identities

Set u=c−a−b, p=ab, D=S²−4B=u²−4p and T=SD+8C=u(u+2a)(u+2b). Let U=D³−32CT, W=4T²−U and V=128CT³−D³U. The usual division-polynomial recurrence evaluated at P gives

    ψ₂=2C, ψ₃=−C²D, ψ₄=−4C⁴T, ψ₅=C⁶U,
    ψ₆=2C⁹DW, ψ₇=C¹²V, ψ₈=−4C¹⁶T(D³W−U²).

The identity x(mP)=−ψ_(m−1)ψ_(m+1)/(Cψ_m²) implies

    x₃=8T/D²,
    x₅=8TDW/U²,
    x₇=8TDW(D³W−U²)/V².

A zero denominator puts the corresponding multiple at infinity. For positive integral x₃, set z=T/C, r=D/(4Cx₃) and s=1−r. Then D³=32CTr and

    x₅=(D/C)(z+8s)/(32s²),
    x₇=(D/(4C))(z+8s)(rz+8s(2r−1))/(z+8rs)².

Because u+2a=c+a−b and u+2b=c+b−a are positive, positivity of x₃ forces u>0.

## Effective bounds

If D>0, then D²≤8SD+64C, so D≤4S+4√(S²+4C)<16c+8√(pc)≤20c+4p. Now a+b≤p+1 gives u²=D+4p≤28p+20+20u, hence u≤10+√(28p+120). For p≥1024 we have c≤p+11+√(28p+120)<5p/4, while c=a+b+u>4√p≥128. Thus D/p<16(5/4)+8√(5/4)<32 and D/C<1/4. Consequently z=8+SD/C<72 and 0<r<1/16. The formula for x₅ gives x₅<(1/4)·80/(32·(15/16)²)<1. The factor rz+8s(2r−1) is negative because rz<72/16 and 8s(1−2r)>8·(15/16)·(7/8). Thus x₇<0.

If D<0, then T>0, U<0, W>0, so x₅<0. Also u<2√p and D²≤8T≤64C. For p≥4096 use c≥2√p and c≤p+1+2√p<5p/4 to obtain |D|/C≤8/√(pc)<1/64. Moreover 1<z≤8: otherwise 7≤8−z=S|D|/C≤2√(8c/p)<2√10<7. Hence −1/256<r<0 and 1<s<257/256. We have z+8rs>0.96, z+8s<17, and |rz+8s(2r−1)|<9, giving 0<x₇<17·9/(256·0.96²)<1.

## Exhaustion and scope

The remaining possibilities have p<1024 for the pair (3,5), p<4096 for (3,7), and 1≤u≤10+floor(√(28p+120)) for either sign of D. The self-contained integer verifier enumerates (a,b,u), rejects zero denominators, checks exact divisibility, and tests positivity. For (3,5), it visits 463558 triples, of which 5393 have positive integral x₃, and produces only (3,8,35) with x₃=x₅=1. For (3,7), it visits 4236989 triples, of which 18062 have positive integral x₃, and produces no positive integral x₇.

An independent agent derived the seven division-polynomial values and checked the sign and height bounds. The finite counts were obtained separately by direct BigInt enumeration. This closes one candidate construction for MO511399. It does not bound the number of positive integral points coming from unrelated points, or prove the full source problem. No Lean verification or canonical submission is claimed.

A separate exact rational chord-and-tangent replay computed 2P, 3P, 5P, 7P on all 18,062 remaining positive-integral-3P candidates without using the fifth- or seventh-division formulas. It independently recovered the same finite survivors.
