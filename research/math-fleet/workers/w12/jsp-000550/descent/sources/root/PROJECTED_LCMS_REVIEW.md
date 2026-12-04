# Independent review of the two projected LCMs

This packet analyzes necessary consequences of a putative original
collision. The projected blocks are longer and generally have unequal
LCMs. No contradiction to the original equal-LCM conjecture follows.

Write Delta=m-n, H=m+n+k+1, D_s=Delta+s and H_t=H+t for |s|,|t|<k.
Let L_D,L_H be the two projected LCMs, G their gcd, and M0 the gcd of
the original block LCMs. Every prime power in M0 has an owner in each
original block and hence divides an appropriate difference and sum.
Thus M0|G.

For F(z)=product_(j=0)^(k-1)(z-k+1+2j), put x=s-t,y=-s-t.
The root checked that gcd(D_s,H_t) divides both 2n+k+1-x and
2m+k+1-y. The exact product ratio aP(m)=bP(n) therefore makes it divide
E=aF(y)-bF(x). Nonzero E give an explicit coefficient-only LCM C with
C<=[2b(3k)^k]^((2k-1)^2). If E=0 and either F value vanishes, both
vanish and the crossing is an actual original owner pair; its gcd
divides twice the corresponding original gcd. Otherwise both x,y have
parity k, so both F values are odd and a,b must both be odd.

The exceptional signed x values form X. The root reviewed the entire
spacing argument bounding |X| by floor((k+1)/2). On the allowed parity
grid, |F(u)| strictly increases for u>=0. For fixed ell, the ratio
|F(u+2ell)|/|F(u)| increases with u whenever u+(u+2ell)<=2k-2.
Consequently two exceptional absolute x values differ by at least4.
The signed count handles zero separately when k is even. This gives

    G | lcm(2M0,C,{2n+k+1-x : x in X}).

In particular X is empty when either coefficient is even. The finite
checker also proves X is empty for all seven length-five coefficient
ratios. This is a statement about the common part of the two projected
LCMs; it does not make either projected LCM equal to the original one.

Under one-way original divisibility, b|lambda_k/k and
m<(k+1)b*Delta. Each projected LCM is bounded below by its product
divided by (2k-2)!. Using M0<=(2m)^k, the displayed divisibility and
the bound on |X|, the root checked every constant in

    min(L_D/G,L_H/G) > m^(k-1-|X|)/B,
    log B < 12k^3 log(3k).

For k>=5, k-1-|X|>=k/5. Hence log m>120k^2 log(3k) implies both
quotients exceed m^(k/10). Every prime-power factor in either projected
LCM is at most3m, so each quotient has more than k/11 prime bases with
strictly larger valuation than in the opposite LCM. These two excess
sets are disjoint. A base can still occur at a smaller exponent on the
opposite side.

The neighboring-separation addendum uses the previous primitive-degree
large-height gcd bounds. Factoring the exact product equation modulo
Delta+1 and Delta-1 isolates a linear residual and k-1 actual owner
gcds. The residual is larger than the coefficient-only factors that
can overlap the opposite projected block. Each neighboring difference
therefore has at least k distinct prime bases and valuation excess
greater than m^(1/(4k)). The reflected calculation has the stated
resonance exactly when k is odd and a+b divides2k. The root checked the
two linear residuals, signs, all grid indices, this divisibility
criterion and the alternative forced shared divisor in the resonant
case. It retains the stronger log m>100k^12 and d=k prerequisites.

The explicit CRT control is deliberately not an original collision.
It has25 shared prime-cube grid edges and the correct periodic defect
ratio6, and its product equation holds modulo a608-bit modulus. Its
actual integer product difference is nonzero and its original LCMs
differ. It shows why those finite local constraints alone do not finish
the original equation.

The frozen PROJECTED_SHA256SUMS digest is
2d75863da2cc41a4862839772bb9fa340d500d5aee3ba3f33a1e48314ed010f7.
The root replay took2.97630s with zero exit, empty stderr and exact
agreement with verified.json. It checks253110 crossings,20978 groups
over69 lengths,278 reflected resonant signs, and the CRT control.
The unbounded conclusions rest on the reviewed symbolic proof.
