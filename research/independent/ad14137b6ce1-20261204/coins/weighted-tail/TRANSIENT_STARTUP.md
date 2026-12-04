# A finite pressure transient reduces the sufficient base to height 327

This supplements the independently audited weighted-moment argument in
WEIGHTED_TAIL.md. It is conditional on the same mathematical ingredients
and an uncompleted finite startup, and is not a root or Lean certificate.

## Improving the pressure prefactor without changing the growth rate

For each of the fourteen rational parameter intervals, let A be the
outward-rounded matrix including the interval-radius factor, and let v
be the existing positive integer certificate. Its checked inequality is
A v <= (237/20) v. The direct and reflected endpoint output vectors are
the same as in check_sharp_splice.py.

Starting from each endpoint output phi, propagate for N=1024 steps with
integer arithmetic. After each step round all entries upward to a common
53-bit mantissa, keeping a separate integer binary exponent. Thus the
stored vector u_N is componentwise at least A^N phi. Set

    b_N = max_i (u_N(i)/v(i)).

For every width l>=N, positivity gives

    A^l phi <= A^(l-N) u_N <= b_N (237/20)^(l-N) v.

The program includes the extra interval-radius factor for the terminal
digit, evaluates the appropriate initial state for each endpoint, and
sums the fourteen direct and reflected coefficients. All matrix
inequalities, vector propagation, powers and maximum ratios are exact
integer/rational bounds. Floating point is printed only for diagnostics.

The recorded total coefficient at depth 1024 is less than 24. Therefore
the end-charged sharp splice gives, for l>=1024,

    bad(l,h) <= 24 (237/20)^l 2^(-12(h-1))
             < 2^(83/5) (237/20)^l 2^(-12h).

The last inequality uses 24^5<2^23. This replaces the earlier factor
2^25. It does not claim the new coefficient for words shorter than 1024.

## Updated weighted-stage parameters

Keep t,a,b0,r,kappa and l from WEIGHTED_TAIL.md. Set

    H=328, c=floor(5h/36)-25, w=s-c.

Throughout 14h/3<=s<64h/7 with h>=H, the minimum permitted l is above
1024. The earlier separation guard l<=s-h-2 still holds, and w-l>=8.
The first-moment bound stays below 3/5.

In the second-moment exponent replace the pressure factor exponent 25 by
83/5 and replace -39*kappa by -25*kappa. The resulting constant is
-3.20543527, still below -16/5, with the same strictly negative height
coefficient. The existing rational prefactor bound therefore gives
4 bad S2/W^2<1/8<(2/5)^2. Every aligned alternative is contradicted.

The exact pressure-window sum is

    sum_(h>=328) 5h*2^(25-floor(5h/36))
      = 0.01775790203622427... < 0.018.

For a wholly rational upper bound on the dense-stage remainder, overcount
from height 324 and round its fractional powers outward. Together with
the pressure mask/fractional terms, the full additional room remains
below 0.018B. Hence a common room bound 0.98B for the finite base through
height 327 is sufficient for all heights.

The program verify_transient_startup.py reads the exact 1024-step receipt,
checks the fixed matrix source hashes, and proves these numerical bounds.
The full problem still needs the finite base and full Lean assembly.
