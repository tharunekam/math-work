# Independent review of the moving index-eight and index-nine lattice bound

This reviews `global2/family_lattice_obstruction.md`, the exact rational-map
height code `family_all_integral.gp`, and the complete small-parameter calculation.
It concerns the integral span of two particular opposite-axis points. It does
not classify an entire rational group and does not exclude an extension whose
new axis has greater rational height than the marked pivot.

The canonical ordinate height used in the argument is a quadratic form on the
Fermat group. For a reduced root ratio A/B, the ordinate is a ratio of A³±B³.
The common gcd divides 2, so its logarithmic height differs from three times
the root-ratio height by at most one binary unit. The previously established
duplication bounds consequently give the two conservative errors −4 and +3
used by `normbits`.

The rational-map height routine was reviewed directly. On the real projective
line it covers the two normalized charts by intervals and bounds a polynomial
from below by the absolute constant coefficient minus the sum of the remaining
absolute coefficients. Iterated exact substitutions cover the original
interval, so taking the minimum of the positive leaf bounds is valid. The
upper bound is the coefficient 1-norm. At finite primes, the resultant limits
possible common factors of the two forms. The separate reversed chart covers
the primitive pairs whose denominator is divisible by the prime. The p-adic
recursion extracts common content and then visits every possible common root;
it therefore bounds all cancellation, including projective infinity. Its
successful completed transcript uses proven prime factors rather than accepting
an unfactored composite remainder.

The Gram estimates follow from

    <P,Q> = (q(P+Q) − q(P) − q(Q))/2.

Subtracting the largest possible absolute off-diagonal from the smaller
diagonal gives a valid lower eigenvalue bound. For a new point with lower root
x and opposite lower axis s, the identity w=1+2x³/(s³−1) gives
H(w)≤2H(s)³H(r)³ when 1<x,1<s and H(x)≤H(r). No bound on the new upper root is
silently imposed. The four pairs of lower and upper bounds in the proof all
satisfy `4*lower > upper` once log₂H(u)≥4. Their lower eigenvalue bounds are
positive there. Thus only a²+b²≤2 is possible in the two-generator lattice.
The four nontrivial signed sums have root-map degree larger than the pivot
degree; their stated certified intercepts force H(u)<4. They cannot occur in
the large-parameter range.

The remaining exact calculation was rerun locally during this review:

    index -8 height bound 30 eligible six-root specializations 10
    candidate lattice pairs evaluated 160 largest squared index threshold 2
    index 9 height bound 30 eligible six-root specializations 14
    candidate lattice pairs evaluated 224 largest squared index threshold 2

The program verifies the positive six-root hypotheses before using the
specialized Gram bounds. It evaluates every nonzero signed pair inside the
resulting norm bound, with rational arithmetic. No candidate passed even the
single-axis positivity and height restrictions. The range through 30 includes
every remaining parameter of height below 16.

The all-height integral-lattice conclusion is supported. A hypothetical full
extension subject to this particular pivot-height condition needs a point
outside each of the two stated integral spans. Rational division points,
independent points, and extensions violating that height ordering remain
separate questions. This is an ordinary mathematical audit; no official Lean
root checker has passed.
