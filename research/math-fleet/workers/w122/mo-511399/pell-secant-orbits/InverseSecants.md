# Inverting the two weighted secants without a coefficient bound

Fix positive integers a<b and x. Write d=1+ax, e=1+bx, f=1+cx and h=±√(def). On the elliptic curve y²=(1+ax)(1+bx)(1+cx) let P₀=(0,1). The second weighted secant abscissas from the input x in WeightedConstants.md are exactly the two abscissas at P±2P₀. Permuting a,b,c gives the same pair. There are only finitely many positive integral third coefficients c>b that produce a distinct positive integral partner, regardless of the size of that partner. Two explicit complete searches follow.

## The group identity

Put g=d+e+f−1 and J=de+df+ef. Both abscissas have the form

    x′ = x (g²−4J+8h)/(g−2h)².

To compute the weighted secant, allow the positive square-class representatives d,e themselves and use the unit roots A=U=1 at x. With V=h/(de), the two rational slopes are k=(e−1)/(e(V−1)) and k=d(V−1)/(d−1). Their product is db/(ea). The signed second root of the conic has A′=(bd+ae(k²+2k))/(bd−ae k²); exchanging the two slopes negates it. In the second slope formula simplification gives A′=[d(e+f+1−d)−2h]/[d(2h−g)]. Substituting x′/x=(dA′²−1)/(d−1) and h²=def gives the displayed result. These calculations are identities of rational functions, so every specialization with nonzero final denominator is covered using the resulting group formula.

Independently scale x to 1, replacing the three coefficients by d−1,e−1,f−1. Write A=(d−1)(e−1)(f−1)=h²−J+g. The chord from (1,h) to (0,1) has third-sum abscissa t=(g−2h)/A and ordinate −1−(h−1)t. A second addition of (0,1) gives abscissa [4+t(g−4+2h)]/(A t²), which simplifies to the claimed symmetric expression divided by x. If g−2h=0, the first addition has abscissa zero and the second is the identity, since x>0. This sign supplies no finite partner.

## A short complete height interval

Set B=de, C=abx²B, m=h−B, r=B−d, s=B−e and D=m²−C. One has rs=C, D=B(g−2h), and

    x′−x = 4xB m(m+r)(m+s)/D².

Indeed B[h(g+2)−(J+h²)]=(h−d)(h−e)(h−B). When |m|>B, the absolute value of the difference is at most 4xB|m|/(|m|−B)², using C<B² and 0<r,s<B. If |m|≥(4x+2)B this is strictly less than one. To see strictness, substituting |m|=(4x+2)B+w in the difference (|m|−B)²−4xB|m| gives B²+(4x+2)Bw+w². Thus every nonzero integral difference satisfies |h|<(4x+3)B.

Write B=b₀S² with b₀ squarefree. For an integral c the rational square input requires h to be an integer multiple of b₀S. It suffices to try positive z≤(4x+3)S, c=(b₀z²−1)/x, and both signs of h=b₀Sz. Keep only positive distinct integral abscissas after substitution in the original equation.

## An independent complete divisor search

An integral difference implies D divides 4xBC(2m+r+s), since

    m(m+r)(m+s)−C(2m+r+s)=(m²−C)(m+r+s).

Multiplication by 2m−r−s shows D divides 4xBC(e−d)². Now take signed w=h/(b₀S), t=w−S, q=D/B=b₀t²−abx² and M=a+b+2abx. The first divisibility gives q | 4ab(b−a)² x⁵ B. In terms of t, the numerator of x′−x over q² is

    4xb₀t [S(q+2abx²)+xMt].

Consequently q divides 4x²b₀t(2abxS+Mt). Multiply this by b₀t(2abxS−Mt) and reduce b₀t²≡abx² modulo q. Since M²−4abB=(a−b)², one obtains q | 4a²b²(b−a)²x⁶. Combining the two constants and using gcd(B,x)=1 gives the smaller condition

    q | 4ab(b−a)²x⁵ gcd(B,ab).

Try both signs of every nonzero divisor q, retain t²=(q+abx²)/b₀, and verify the original integral partner for both signs of t. All factors of the divisor bound come from a,b,b−a,x and gcd(B,ab).

## Replay

The two inversions agreed on 855 small (a,b,x) cases, recovering the same 173 ordered coefficient/partner pairs. The rectangle computation took 1≤a≤48, a<b≤192 and 1≤x≤32. It retained every third coefficient admitting a distinct positive integral secant partner. It recovered all five known marks on (1,5,26) and Petričević’s (5,24,3749). The catalog calculation takes every distinct (a,b,x) in source-models.json with a,b the two smallest coefficients, x≤10⁹, ab≤10¹² and 1+bx≤10¹². Its 461 cases took 62,378,190 interval or divisor visits, yielded 651 ordered links and 496 coefficient triples. All four recovered five-input triples are previously recorded: (1,5,26), (1,8,28440881), (1,10,1407) and (5,24,3749). The four-input catalog and Construction.md give the source of the original heights and published examples. For the third triple the secant links 36 and 96236. For the second it links 609960 and 20720703.

For every surviving curve, the source also tested integer translates by nP₀ and every rational 2-torsion point through |n|≤6, as well as all small positive heights through 8192 or 131072 according to the recorded settings. Four-mark cases used |n|≤10 with further integral chord and rational-half tests. The coefficient and secant-partner enumeration is exhaustive on its specified base triples; the other height tests are finite. No six-input example was found. The four five-input controls are positive normalizations of the original cubic.

Run `node inverse-secants.mjs controls` or `node inverse-secants.mjs catalog` for either inverse-method replay. The rectangle command is `node inverse-secant-box.mjs 48 192 1 1 131072` for the first shard. The JSON supplies the ten x ranges and their full results; model counts in separate rectangle shards may overlap. SecantTranslate.lean contains seven algebraic identities, with a pinned native-kernel check configured on publication.
