# Independent review: compact covers and projected primes

The original JSP-000550 conjecture remains open. These packets preserve
exact representations useful for the current point search and prove
additional necessary conditions on a hypothetical length-five collision.
Neither packet supplies a new global point or a contradiction.

## Three compact covers

The frozen SMALL_MODELS_SHA256SUMS digest is
f0da061f606623e6d8a86c9bf0be1f026ff7b7cd094b8b9f4823520247991b08.
The root separately included the transitive global-Fisher and local-chart
manifests, because the five-file compact-model manifest alone does not pin
all imported original data. The root replay reconstructed each original
matching conic, multiplied the two exact change-of-coordinate matrices,
checked its nonzero determinant, and verified all fifteen displayed
quartic coefficients in the fixed integral basis. It also checked the
unchanged invariants and marked cubic-covariant identities.

The transformation is g_new(X,Z)=g_old(U(X,Z))/det(U)^2. Thus the inverse
map on double covers multiplies the new square-root coordinate by det(U).
Both directions are defined by invertible exact field operations; the
usual smooth-curve extension handles projective exceptional coordinates.
The largest coefficient numerators now have 15, 19 and 14 digits. The
floating-point search used to find U is not a premise of the certificate.
Actual root execution took 10.52565 seconds, returned zero with empty
stderr, and matched model_replay.json exactly. There is no new point or
rank upper bound in this packet.

## Prime bases in the projected length-five blocks

The LINES_SHA256SUMS digest is
fad56fc23b949e32aab2c665421cee6de8b78ccff46092bd9aced943db2c4966.
The prerequisite is the retained exact determinant-strip exclusion through
reduced center denominator 10^2000. The frozen cutoff has 22,296 directions
and empty scale windows in every case. Together with the earlier full-grid
auxiliary proof, every hypothetical collision has x>10^2000 and twenty-five
pairwise coprime original maximal-prime-power packets W_cd>10^167. The new
packet uses these prerequisites; its replay does not rerun or replace them.

For each noncentral projected term L=y-sigma*x+s, remove all original grid
roots, with their full multiplicities, from aF(sigma*X-s)-bF(X)=T(X)Q(X).
At four fully tangent sites Q is constant and the argument is omitted.
For the other 108 sites, R=L/gcd(L,T(x)) divides the nonconstant Q(x).
No Q(c) vanishes at an original owner c. The exact auxiliary G has total
degree at most ten and Y-degree at most four. Its direct polynomial-division
certificates imply g_c^(11e_c) divides D_c G(x,y), where g_c=gcd(L,x-c).

The root checked the nonvanishing argument: a*alpha is integral, the top
homogeneous coefficient h(alpha) is nonzero because deg h<=4<deg alpha=5,
and the field norm gives |h(alpha)|>=1/(a^20*(80H0)^4). The lower terms
and the derivative bound give 1680H0/x if G(x,y)=0. The resulting cutoff
has at most 1,073 digits, less than the known lower bound on x.

Two original owners differ by at most four. Apart from at most one g_c
at each prime, their valuations are bounded by those in 60. Since the
total retained multiplicity is at most four, multiplying the jet bounds
loses at most 60^44. The absolute value of G is at most 720H0*x^10.
The earlier product-ratio inequality m<6b(m-n), b<=12, and disjointness
give L>x/360, including the smallest difference-block shift.

An intersection with the opposite projected block gives
2x= sigma(s-t) modulo the shared divisor. Clearing 2^deg Q before reducing
Q(x) proves the gcd divides the explicitly nonzero evaluation constant C;
this works at the dyadic prime as well. Therefore

    (R/gcd(R,M_opposite))^11
      > x/(360^11*C^11*60^44*D*720*H0).

The denominator has at most 469 digits, giving an excess greater than
10^139. Choose a prime in each excess whose exponent exceeds its exponent
in lcm(1,...,8). Within one bank the primes differ because terms differ
by at most eight. Between banks they differ because the chosen valuation
is strictly greater in that bank. The owner and crossing evaluations give
finite allowed prime sets for primes still present in the original or
opposite LCM. The matching bounds are certified by explicit vertex covers
of the same size, rather than an unproved optimization output.

Finally, the original-owner evaluation lcm K has at most sixteen digits.
Since gcd(R,M) divides K, each packet W_cd>K supplies a distinct original
prime power not used by any projected excess. For coefficients 2 and 6
there are sixteen projected choices, at least ten absent from the original
M, and at least forty-one distinct prime bases in the combined projected
LCMs. The corresponding counts for every other ratio are preserved in the
packet. These primes may divide the projected blocks without dividing M;
their existence does not contradict original equality.

The root replay checked all 108 integer auxiliaries, 264 jet identities,
height constants, rational crossing evaluations and matching/vertex-cover
certificates. It took 0.66344 seconds, returned zero with empty stderr, and
matched verified.json exactly. The unbounded deduction is the reviewed
mathematical proof above, not a conclusion from a finite scan.
