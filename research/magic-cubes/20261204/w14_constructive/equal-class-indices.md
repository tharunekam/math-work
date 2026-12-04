# Local restrictions on rectangles whose two gaps have the same cube class

Let D be a positive cube-free integer and P a rational nontorsion point of the Fermat cubic U³−L³=D, with origin (1:1:0). Write (Uₙ,Lₙ) for nP. If k,l are distinct nonzero signed integers, then for every p≥5 dividing D,

    vₚ(Lₖ³−Lₗ³) = vₚ(k³−l³) + 3vₚ(L₁) − 3vₚ(kl).

In particular, if copies of kP,lP are two parallel sides of a rational cube rectangle and the two axis gaps have the same nonzero cube class, then

    vₚ(D) ≡ vₚ(k³−l³) (mod 3)       for every p≥5 dividing D.

In particular, for each fixed signed pair k,l the allowed D form a finite, explicit set. Start with 2ᵃ3ᵇ (0≤a,b≤2) and multiply by any subset of the factors p^e with p≥5 and e=vₚ(k³−l³) mod 3 nonzero. There is no positivity assumption in the local statement. For positive rectangles it gives an index restriction for any cyclic group containing the two sides. For a rank-one twist with torsion-free rational group the common generator automatically supplies the required indices.

Here is the proof. Work in the p-adic field containing a primitive cube root of unity ω and a cube root δ of D. Normalize v(p)=1. The constant Fermat curve E of equation X³−Y³=1 has good reduction. The rescaling of P is (U₁/δ,L₁/δ). The valuations of U₁,L₁ agree and are ≤0: both could not have positive valuation since v(D) is 1 or 2, and unequal valuations would make v(D) divisible by three. Thus the reduction of this point is one of the three points at infinity. Each infinity point is a flex and has an actual lift T of order dividing three. Translate by −T to a point Q in the formal group at the origin.

Translation by any infinity flex preserves Y³. Indeed (X,Y)↦(ωX,ω²Y) sends the origin to another infinity point and acts trivially on the invariant differential dX/Y², so it is a translation in characteristic zero. Its powers permute the three infinity points. The local uniformizer t=1/Y at the origin therefore satisfies v(t(Q))=v(δ)−v(L₁)≥1/3. The integral formal group logarithm is an isometry on parameters of valuation greater than 1/(p−1), which includes this disk when p≥5. One can see the isometry directly by integrating the invariant differential with unit constant term: its n-th logarithm coefficient has denominator dividing n, and all terms of degree at least two have strictly larger valuation in this disk. The same remains true after all integral endomorphisms below.

Let ρ:(X,Y)↦(ωX,ωY). This endomorphism fixes the origin, multiplies t by ω⁻¹ exactly, and acts on the logarithm by ω⁻¹. Denote by zₙ the parameter t(nQ). Then

    v(zₙ) = v(n)+v(t(Q)),
    v(zₗ−ω⁻ʲzₖ) = v(l−ω⁻ʲk)+v(t(Q))      (j=0,1,2).

For the second formula, formal subtraction has the same valuation as the ordinary difference of its two input parameters, since their difference divides the formal difference with unit quotient. Its logarithm equals (l−ω⁻ʲk) times the logarithm of Q. Multiplying the three differences gives the valuation of zₗ³−zₖ³. Translation invariance gives Lₙ³=D/zₙ³. Substitution proves the displayed valuation formula.

## The doubled side

For (k,l)=(1,2), the only possible cube class of the common gap of a strictly positive, distinct rectangle is 7. This stronger conclusion includes 2 and 3. It leaves rational points of this one twist to classify.

Normalize the original point to (u,1) with u=U/L>1 and scale the gap to u³−1. Doubling gives

    L₂ = u(2−u³)/(1+u³),    U₂ = (2u³−1)/(1+u³).

Put v=u³, z=v+1/v and h=1/(z−2). Direct algebra gives

    −(L₂³−1)/(u³−1) = ((v−1)/(v+1))³ (1−h+7h²).

Negation is a rational cube factor. Write u=a/b with positive coprime a,b and V=a³−b³>0, so h=(ab)³/V². Consequently a matching cube class forces

    (V⁴−(ab)³V²+7(ab)⁶)/V⁴

to be a rational cube. If p|V and p≠7 then p∤ab, the numerator is a p-unit, and vₚ(V) is divisible by three. If 7|V the numerator has 7-adic valuation exactly one, forcing v₇(V)≡1 modulo three. Hence either V is an integer cube, excluded by the exponent-three Fermat theorem for a,b>0, or V=7c³ for an integer c>0.

For the residual twist write r=ab/c². The cube test above reduces to

    s³ = r⁶−7r³+343.

Here (a/c)³−(b/c)³=7 must also hold. One further necessary condition is 3|c. Otherwise reduce cubes modulo 243. For every triple of cube residues A,B,C with C a unit and A−B=7C, define t=AB/C². Enumeration gives only (t,t²−7t+343)=(8,108) or (170,108) modulo 243. The residue 108 is not a cube modulo 243: it has valuation three and its quotient by 27 is 4 modulo 9, while unit cubes modulo 9 are ±1. Taking A=a³, B=b³, C=c³ proves the claim. The arithmetic generating this two-row table is in equal_gap_243.py.

The curve of the last cube condition has several small quotients. For example Z=r+7/r and W=s/r give W³=Z³−21Z−7; this elliptic quotient has minimal model y²+y=x³+12 and rational rank one. Its rank therefore supplies no rank-zero exclusion. All index restrictions and reductions concern equal-cube-class rectangles and do not establish the nine-cube target.
