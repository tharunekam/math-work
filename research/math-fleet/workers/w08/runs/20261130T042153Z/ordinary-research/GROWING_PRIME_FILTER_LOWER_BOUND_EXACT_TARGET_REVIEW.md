# Independent review of the growing-prime-filter lower bound

**Result: PASS, with no correction requested.** The note supplies a valid
uniform quantitative argument. It does not interchange the limits of the
earlier fixed-filter theorem. No numerical scan or compiler check was
needed for this ordinary mathematical review.

## Uniform progression estimate

The base family and its cube lower bound depend only on the fixed width and
chosen prime. Its constants c and d0 can therefore be chosen before any
modulus or residue. A positive period modulo M can be chosen at most M-1.
The odd-prime construction then has penalty at most 1+(M-1)^2, and the
binary construction has penalty at most M*(M-1). Both are at most M^2;
modulus one uses the identity map.

Choosing d=floor(log_p(X+1))-M^2 and retaining the explicit condition d>=d0
makes every injected integer at most X. The original cube lower bound gives
(c/lambda)*lambda^(-M^2)*(X+1)^sigma. Neither c nor d0 varies with M or the
residue. This is the essential uniform estimate: the entire modulus cost
is displayed instead of being hidden in an implicit constant.

## Forcing modulus and the elementary prime-product bound

The chosen C_L contains the full forcing powers of all primes at most L.
This is a valid coarse constant independent of the chosen failing prime and
of the cutoff. Including that prime in C_L does not include it in the actual
forcing modulus. Primes greater than L have forcing exponent one, so the
bound M_Y<=C_L*P(Y) follows directly.

The self-contained dyadic argument proves the claimed P(Y)<=16^Y bound.
For every positive m, each prime in (m,2m] occurs once in (2m)! and not in
either denominator factorial. Their product divides the central binomial
coefficient and is at most 4^m. Multiplication over the dyadic intervals
through 2^k, where Y<=2^k<2Y, gives 4^(2^k-1)<16^Y. The intervals include
all relevant primes, including two, and no prime-distribution estimate is
being assumed.

## Growing cutoff and the logarithmic exponent

The maximum with two in the cutoff is correctly handled only after X is
sufficiently large for it to be inactive. Then
16^(2Y(X))<=sqrt(log X), so M_Y^2<=C_L^2*sqrt(log X). This is lower order
than log X and therefore satisfies the same fixed input-height threshold
eventually. Applying the uniform progression estimate at each X directly
is legitimate even though the modulus changes.

The resulting family passes every selected individual test, pays each
selected non-target whole-window test, and still fails at the target prime.
Its lower count is

    (c/lambda) X^sigma exp(-C_L^2 log(lambda) sqrt(log X)).

For one fixed prime attaining sigma_L, this is a lower bound for the defined
residual error R_L(X). The unrestricted small-prime error gives the matching
upper exponent independently of the cutoff. Dividing logarithms by log X
eliminates the displayed square-root logarithmic loss. The lower bound also
guarantees that R_L(X) is positive for all sufficiently large X, so the
limiting logarithm is well-defined.

The endpoint-cutoff corollary is sound. Monotonicity gives Y(n)<=Y(X) for
n<=X, so every endpoint passing the height cutoff passes its own cutoff.
The pointwise-filtered count lies between R_L(X) and the unrestricted B_L(X).

## Scope and provenance

This proves the logarithmic exponent sigma_L and an explicit lower loss. It
does not supply a fixed positive Theta constant for the growing cutoff.
The error definition still restricts the failed prime to p<L. Primes above
the cutoff remain uncontrolled, and the construction gives no full governor
run or successful aligned endpoint. Its failing-prime divisibility remains
incompatible with the corresponding R4 alignment condition.

Reviewed note SHA256: `27a95dedda899e62aaba4374cd62ee5a3dc2b4053c5225fd46e4f8991c00826c`.
The JSON report binds the unchanged general finite-filter theorem, its
independent review, and the joint-count upper bound. No earlier frozen
artifact was changed, and no new Lean or catalog verdict is claimed.
