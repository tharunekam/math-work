# MO511399: complete fixed-pair classification, moving rational anchor

Research only; the registered six-input existential is not solved. Source:
Andrej Dujella, MathOverflow 511399. The historical five-mark curve
(1,55,276) is Vinko Petričević's example, also the first specialization of
Christopher Sadowski's five-mark family. This work preserves that credit.
Input checkpoint: 9d5189ed44b9f253aad8357b15bcaef7de1d9dfe.

## Theorem (restricted family, all rational anchors)

Let F(x)=1+A x+B x²+C x³=(1+ax)(1+bx)(1+cx), with distinct positive
integer a,b,c. Suppose signed integral points with abscissas 8,89 and 4,17
form two chords with the same third intersection R=(h,k), counted with
multiplicity. Then {a,b,c}={1,55,276}; up to simultaneous reversal of all
ordinate signs, h=779/46, k=406725/46, and the two chord slopes are 1321
and 769. In particular no three disjoint positive integer chord pairs
sharing R can contain these two designated pairs. This does not exclude
other choices of four marks or pairings, or a six-input curve without
three chords sharing a common third intersection.

### Exact two-parameter construction

Write the lines l_i=d_i x+e_i, with (S_1,P_1)=(97,712) and
(S_2,P_2)=(21,68). Then

    F(x)-l_i(x)^2=C(x-h)(x²-S_i x+P_i).

Comparing quadratic coefficients gives d_1²-d_2²=76C. The denominators
of d_1,d_2 divide 81 and 13, respectively, because their ordinates are
integers. These denominators are coprime. Since their squares differ by
an integer, both d_i are integers (multiply by 81²13² and reduce modulo
each of the two coprime squares). Both intercepts are integers as well.
The slopes have neither equal nor opposite values because C>0.

If h=0, e_1=e_2=k=±1. Comparing linear coefficients and dividing by
nonzero d_1-d_2 gives d_1+d_2=-38k/161, impossible for integers.
For h≠0, subtract the two constant terms e_i²-C h P_i=1 and use
(e_1-e_2)=-(d_1-d_2)h. This gives

    e_1+e_2=-(161/19)(d_1+d_2).

Put d_1+d_2=19u, d_1-d_2=v, e_2-e_1=w. Reversing all signs if
necessary, u>0 and v>0 since C=uv/4. Then h=w/v and

    (161u+w)²-712u w=4,
    (w-195u)²-12104u²=4.

Parity of the intercepts implies z=(w-195u)/2 is integral and
z²-3026u²=1. Modulo 4 this forces u even, and parity of the slopes forces
v even. Write u=2U, v=2V. We obtain the following complete necessary
parameterization, with U,V positive integers and z integral:

    z²-12104 U²=1,
    d_1=19U+V,       d_2=19U-V,
    e_1=-356U-z,     e_2=34U+z,
    h=(195U+z)/V,
    A=5387U²+59Uz-2Vz,
    B=166U²-59UV+V²-Uz,
    C=UV.

Conversely, these formulas produce an integer-coefficient cubic with
constant 1 and four integral square values for every such U,V,z; both
chord identities follow by expansion using the displayed Pell relation.
They do not guarantee that the cubic has three positive integral slopes.
The independent symbolic audit checks the identities. Thus this is a
constructive moving-anchor family, not a bounded scan in h.

### Complete split-positive classification

There is no U in 1..54: for these U, 12104U²+1 is strictly between
(110U)² and (110U+1)². At U=55 we have |z|=6051. For all possible U,
write q=|z|/U and r=V/U. Then

    5500909/50000 < sqrt(12104) < q <= 6051/55.

Positive distinct integer slopes imply A<=C, since A/C is the sum of
three reciprocal pair products and is at most 1/2+1/3+1/6=1.

If z>0, A/U²=5387+59q-2qr. Positivity forces r<54, and A<=C forces
r>1 (for r<=1, A/U²>=5387+57q>r). But B/U²=r²-59r+166-q is negative
throughout [1,58], by convexity and the endpoint value 108-q<0.
So z<0. The inequality A<=C gives

    r <= (59q-5387)/(2q-1) <= 60724/12047 < 5041/1000.

The rational function r-59+(166+q)/r is decreasing over this range for
fixed q, because r²<166+q. Therefore

    B/C = r-59+(166+q)/r > 56491/71000 > 47/60.

If the three distinct positive integer slopes were all at least 3, then
B/C<=1/3+1/4+1/5=47/60, a contradiction. The least slope is 1 or 2.

For P(X)=X³-A X²+B X-C, viewed as a quadratic in V after setting X=2,
the discriminant, using z²-12104U²=1, is 958545 U². The integer 958545
lies strictly between 979² and 980². A rational root V is impossible.
At X=1 the discriminant is 72900 U²=(270U)², so

    V=-z+165U  or  V=-z-105U.

The first contradicts r<5041/1000. Thus V=-z-105U. The remaining two
slopes would be the roots of

    Q(X)=X²-(A-1)X+C,
    A-1=29595U²+269Uz+1, C=-Uz-105U².

At 45, Q(45)=1980+(12106q-1331880)U²>0, using q>5500909/50000;
12106*(5500909/50000)-1331880=2177/25000>0. At 46,

    Q(46)=2070-225U(6051U-55|z|).

For U>55, q<6051/55, and the parenthesized factor is a positive integer.
Consequently Q(46)<0 and Q has a nonintegral real root in (45,46), which
excludes integral b,c. Only U=55,z=-6051,V=276 survives. Its cubic is
(A,B,C)=(332,15511,15180), with slopes (1,55,276) and the asserted anchor.
The independently replayed complete chord complement enumeration uses
N=256 as an exclusive bound on the smaller positive mark, without a bound
on the larger mark. Its three distinct pairs are (4,17),(8,89),
(17,4870844); the overlap at 17 is unavoidable. Thus the restricted
three-disjoint-pair construction fails globally for the two fixed pairs.

## General norm construction and changing the second mark

For two prescribed positive integer pairs with coprime within-pair
differences, let s=S_1-S_2≠0, p=P_1-P_2, g=gcd(s,p)>0, n=s/g, m=p/g.
The same comparison for a nonzero anchor gives integer line slopes and
intercepts, d_1+d_2=n u, d_1-d_2=v, e_1+e_2=-m u, e_2-e_1=w,
C=uv/g>0, h=w/v. We can take u,v>0. Define Z=g w-(P_1+P_2)u.
Then the constant term identity is equivalent to

    Z²-4P_1P_2 u²=4g².

For any positive integral slope a, let F_i(a)=1+S_i a+P_i a². The
identity at x=-1/a gives, with K=v+a w,

    g a (K+(am+n)u)²=4u K F_1(a).

The discriminant of this quadratic in K is 16u² F_1(a)F_2(a). Thus a
necessary condition is that the product of all four (1+a x) be a square;
and each sign of its square root gives the linear formula

    v+a w = u (F_1(a)+F_2(a) ± 2 sqrt(F_1(a)F_2(a)))/(g a).

This elementary derivation is related to the usual 2-descent squareclass
constraint; no literature novelty claim is made. It gives a concrete
construction: choose pairs, a square quartic value at a, a norm solution,
then calculate v, the three coefficients, and factor out a. The other two
slopes must be distinct positive integers and the resulting points must
be checked. Cases h=0, s=0, or noncoprime pair differences require separate
analysis.

For a=1, keep (8,89) and replace (4,17) by (4,t). Since
F_1(1)F_2(1)=4050(1+t), choose t=18j²-1 (j>=1). This makes the product
a square and gcd(81,t-4)=1. The norm construction was tested exactly for
1<=j<=250, 1<=u<=5000, both signs of Z and both root branches. Seven norm
solutions yielded 17 integral coefficient triples (with a=1); only the
historical (1,55,276) had three distinct positive integer slopes. Its
complete chord complement scan was the one above. This latter varying-mark
search is finite, not a global exclusion of the family. Exact source and
receipt are retained.

## All tangent anchors among the six marks

A different algebraic restriction sets h equal to one of the six marks,
so the corresponding chord is tangent at R (intersection multiplicity
is counted). For all 15 pairings of five historical marks plus a sixth T,
and all six choices of h, the inverse pencil is a rational function of T.
Use A>=6, B>=11, C>=6, A²>=3B, B²>=3AC, positive Delta, and a nonzero
interpolation determinant. For a reduced rational coefficient N(T)/D(T),
write N=QD+R, and let l clear the rational denominators of Q. At integer T,
if N/D is integral then lR(T)/D(T) is integral; hence R(T)=0 or
(lR(T))²>=D(T)². This gives an additional polynomial sign condition.
The exact Bernstein interval scan certified all tails and left only 63
(pairing, anchor, T) cases, all checked for integrality of A,B,C. None
had all three integral. This exhausts this special moving-anchor model,
not all rational h. A second implementation using matrix interpolation and recentered
interval Horner (not Cramer or Bernstein) independently reproduced all
90 bands, the 63 retained cases and zero integral coefficient triples.

No new six-witness example, exact root Lean proof, official checker
acceptance, upstream submission, or prize/novelty claim is made.
