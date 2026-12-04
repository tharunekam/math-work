# A joint dimension potential and a smaller conditional finite startup

Assume the archived fractional-transfer, sparse-cone and small-height
lemmas, the sharp splice pressure bound from joins/FINITE_STARTUP.md,
and the separated-side lemma in SEPARATED_PROTECTION.md. If all heights
below 1210 have sufficient normalized room at most .98 at dimension
s≥3h+1 (using the established low-height exceptions), then every larger
height has sufficient room strictly below one. This leaves the stated
finite base outstanding. The argument is a paper deduction with exact
arithmetic in verify_joint_budget.py.

Use the original convention h for a ray height, Q for its dyadic step,
and s=log₂(B/Q). A mask failure at its q-th included bit e has new
dimension j=s−e. A fractional transition satisfies j−q≥s−h+1.
Whenever 64h≤7s the archived cone terminates the argument for 3/64
room, already covered by the base reserve.

## Deterministic stages when 3h+1≤s≤14h/3

Put l=min(floor((11h−36)/3), s−ceil(h/8)). Code each difference
below 2^l using the established at-most-three-per-sign blocks of eleven
positions, placed from the high end with a final shorter low block.
Any length r≤3 or r≤7 at the low end costs at most one or two digits
respectively, from the analogous complete three- and seven-bit signed
residue tables. An extra top positive carry costs one digit. At
l=floor((11h−36)/3) the respective remainders modulo eleven for
h=0,1,2 modulo three are 10,2,6, and in every case the total maximum
sign count including the carry is h−2. Shorter lengths do not raise
this bound.

If the q-th bit on one side is at exponent e, for q≥2 write q=2+3k+r
with 0≤r≤2. It requires l−e≥11k+1+r because of the terminal digit and
the capacity of the high full blocks. Hence 3(l−e)≥11q−35; q=1 also
obeys this inequality. Since s−l≥ceil(h/8), these masks meet all
the dimension guards j≥3q+1 at the heights under discussion. The joint
integer potential T=3s−11h strictly increases at every deterministic
mask transition:

    T' ≥ 3s−3l−35 ≥ T+1.

A fractional step of any height has T'−T≥3+8(h−q). Thus during an
uninterrupted run of deterministic stages travel may be charged once
per integer value of T, even if heights drop. In this domain
3−2h≤T≤3h. If E(h) is any decreasing cost envelope and h≥H, a
sufficient budget for one such run is the sum over T of
E(max(H,ceil((3−T)/2),ceil(T/3))). This potential need not increase
at pressure-mask transitions. The numerical conclusion below remains
valid with arbitrary returns from the pressure domain because it
conservatively charges each actual (h,s) at most once over an entire
descent: height cannot increase, and at unchanged height s strictly rises.

Write M(s,h)=Σ_(i<h)(h−i)binom(s,i) for the residual count. All
differences below 2^l are forbidden for protected centers, so among
at most 4·2^(s−l) bins there is at most one center per bin. Thus
4M·2^(s−l)+1 sampled sites suffice. The joint travel including
both the fractional increment and the mask-value allowance is bounded by

    E(h)=16896·2^(−h/6)+16·2^(h/8)(27/32)^h
         +2^(1−h/8)+2^(1−2h).

Indeed M≤t/(1−t)^2 · (1+t)^s t^(−h) for 0<t<1 by the
binomial theorem and Σ_j j t^j=t/(1−t)^2. Take t=3/11 and
s≤14h/3 to obtain M≤(33/64)2^(7h/2), using
14^28<2^21 3^6 11^22. This bounds 4M/2^l when the first choice
of l is active. For the second, t=1/2 gives
M/2^s≤2(27/32)^h since s≥3h. Mask value is strictly below
2^(l+1−s); the sampled plus fractional overhead is at most
(1+2^h)2^(−s). These inequalities prove the envelope. For every
h, fewer than 2h integer dimensions occur in this range. Every term of
E(h) decreases by a factor ≤15/16 per height. Thus all such stages at
h≥H cost at most (32H+480)E(H), even if pressure stages intervene.

## Pressure stages when 14h/3≤s<64h/7

Let l=floor(1000(s+12h−25)/4567). It obeys l≤s−h−2:
after clearing denominators this follows from
3567s−16567h+15866≥0 at s≥14h/3. The separated-side lemma then gives
j≥s−l+2q−2≥3q+1 for every designated prefix q≤h−1. A short
undesignated side needs no protection. All ordinary budget-good signed
differences are therefore available for the same packing argument.

The inherited sharp splice gives at most
2^25(237/20)^l 2^(−12h)≤2^(s−l) bad differences.
The last inequality follows from log₂(237/20)<3.567 and the choice of l.
At most 4·2^(s−l) bins are relevant. By the earlier twice-per-difference
bound and the quadratic occupancy inequality, at most 8·2^(s−l)
centers occur. A sampled window longer than 8M·2^(s−l) suffices.
Its count contribution in units of B is ≤8M·2^(−l).
The mask plus fractional overhead is at most 2^(−h−1)+2^(1−3h)
using the bounds on l and s. Fewer than 10h pressure dimensions
occur at any height.

The double sum of count contributions admits a closed generating function
bound. Set x=859184/10^6, y=161820/10^6, t=x/(1−x), and ρ=ty<1.
The checker verifies x≥2^(−1000/4567), y≥2^(−12000/4567) and
16·2^(25000/4567)<712 by integer powers. Hence
8·2^(−l)≤712 x^s y^h. Summing even over all s≥0 is valid.
The identity Σ_(s≥0) binom(s,i)x^s=t^i/(1−x) now gives

    Σ_(s≥0) x^s M(s,h) ≤ t^h · t/((1−x)(t−1)^2).

Indeed substitute i=h−j and sum j/t^j to infinity. Summing h≥H gives
the pressure count bound

    712 t ρ^H / [(1−x)(t−1)^2(1−ρ)].

At H=1210 this is less than .018868. For the remaining positive charges
it is enough to overcount even from H=1200; the checker proves that the
dense contribution and the pressure mask/fractional overhead together
are below 3·10^(−38). Thus the total increment above the finite base
is below .019B. The threshold 1210 is sufficient, not claimed sharp.
