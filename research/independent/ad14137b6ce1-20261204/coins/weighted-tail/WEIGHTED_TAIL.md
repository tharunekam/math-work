# Weighted endpoint moments: a conditional startup through height 431

This is a new paper argument, with an exact arithmetic replay. It is not
a solution of the root or a Lean certificate. It uses the already audited
fractional transfer, sparse cone, separated-mask protection, signed-price
pressure, and deterministic dense stages. Assuming the established
low-height exceptions and corridor room at most 0.98B for all heights
below 432 at dimensions s >= 3h+1, the following bounds give every higher
height with room below B.

## A weighted replacement for residual counts

Write m=h-1. The residual alphabet consists of integers b*2^s+x with
b>=0, 0<=x<2^s, and cost b+popcount(x)<=m. Fix 0<t<1. Its indicator is
bounded above by t^(-m) times the positive weight t^(b+popcount(x)).
Keep the whole infinite weighted alphabet; this is an upper bound.

Take W=2^w, D=2^l, c=s-w>=1, k=w-l>=0, R=2^k, and G=(1+t)^w.
For a high W-block q>=0 its weighted coefficient is

    a(q)=t^(floor(q/2^c)+popcount(q mod 2^c)).

Set a(-1)=0. For a starting point jD in a W-block, the weighted interval
mass divided by G is (1-p_j)a(q)+p_j a(q+1), where p_j is the fraction
of the low-w weighted mass before jD. The value p_j is independent of q,
with p_0=0 and p_R=1. The interval mass is monotone inside each block.
Thus its safe D-bin upper weight is its larger endpoint mass.

Put A=sum_q a(q)^2=(1+t^2)^c/(1-t^2). Summing the convex-square inequality
over q shows that, at every fixed endpoint j, the squared masses sum to
at most G^2 A. Replacing left endpoints by right endpoints on increasing
blocks adds, summed over all j, exactly

    G^2 J,  J=sum_q (a(q+1)^2-a(q)^2)_+ = (1+t^2)^(c-1).

The last identity can be obtained from decreasing blocks: the coefficient
decreases only when q has zero trailing ones. Summing the difference
(1-t^2)t^(2b+2popcount(prefix)) over b and prefixes gives J. The boundary
q=-1 and the infinite tail are included; the sequence tends to zero.
The analogous first-power calculation gives J1=(1+t)^(c-1).

Consequently the upper bin weights of the original residual alphabet have
first and second moments bounded by

    S1 <= t^(-m) (1+t)^s [ R/(1-t) + 1/(1+t) ],
    S2 <= t^(-2m) G^2 [ R A + J ].

These formulas allow arbitrary phase of the original ray: the bin
coordinate is the integer residual (N-C)/Q. They use the edge-aligned
endpoint construction, not an arbitrary shift of the residual alphabet.

If b is an upper bound for the number of allowed positive differences
below D, the previously proved at-most-two-pairs property gives

    covered sites <= S1 + sqrt(4 b S2).

This follows by writing each bin's center count as at most one plus the
square root of twice its pair count, then applying Cauchy--Schwarz.

## Parameters in the pressure region

Let h>=432 and 14h/3<=s<64h/7. Use the exact rationals

    t=10/61, a=21901/100000, b0=260881/100000,
    r=3567/1000, kappa=601/1000,
    l=ceil(a*s+b0*(h-1)+1),
    c=floor(5h/36)-39, w=s-c.

The arithmetic checker proves

    1+t <= 2^a, 1/t <= 2^b0,
    237/20 < 2^r,
    2(1+t^2)/(1+t)^2 <= 2^kappa.

The dimensions satisfy c>=1, l<=s-h-2, and w-l>=8. The last two
inequalities follow already at s=14h/3 and h=432, with positive linear
coefficients thereafter. Thus all budget-good signed differences below
D can be protected by the separated-side lemma and the lower-height
corridors, and R>=256.

The choice of l and the first-moment formula give

    S1/W <= (1/2)[1/(1-t) + 1/(256(1+t))] < 3/5.

For the second moment, use the inherited bound

    bad(l,h) <= 2^25 (237/20)^l 2^(-12h).

After substituting the moment formula and R>=256, one gets

    4 bad(l,h) S2/W^2
      <= [257/(256(1-t^2))] 2^E,
    E = 27 + ((r+1)a-1)s + ((r+1)b0-12)h
        -(r+1)b0 + 2(r-1) + kappa*c.

Here ((r+1)a-1)>0, so s<=64h/7 and c<=5h/36-39 give

    E <= -3.21943527 - (587407/6300000000) h < -16/5.

The prefactor is below 9/8, and (9/8)^5<2. Therefore the displayed
normalized second-moment contribution is below 1/8, which is below
(2/5)^2. The aligned alternative cannot cover W sites. The fractional
alternative transfers to a later same-height state or a lower height,
exactly as in the existing corridor argument.

## Sum of every possible higher-height stage

The height never rises and dimension strictly increases when the height
stays fixed. We may therefore charge each (h,s) only once, even when a
mask transition returns to the dense region. There are fewer than 5h
integer pressure dimensions at each height. The travel, mask allowance,
and fractional overhead per pressure stage are bounded by

    2^(-c) + 2^(-h-1) + 2^(1-3h).

Since c=floor(5h/36)-39, the exact periodic geometric sum gives

    sum_(h>=432) 5h*2^(39-floor(5h/36)) < 0.016.

The sum is 0.015853848095118812..., as a rational number in the receipt.
The pressure mask and fractional terms are smaller than 10^-100.

For 3h+1<=s<=14h/3, retain the audited 11-bit deterministic stages and
their decreasing envelope E_dense(h) from JOINT_BUDGET.md. Its total is
at most (32H+480)E_dense(H) at H=432, which is smaller than 10^-9.
The sparse cone at 64h<=7s is already covered by the 0.98 base reserve.
Thus all higher-height additions together are below 0.017B, and a finite
base with room at most 0.98B leaves a strict margin below B.

Heights ten through 431 are still outstanding at the time of this
deduction. Full formalization and the original-root checker also remain.
