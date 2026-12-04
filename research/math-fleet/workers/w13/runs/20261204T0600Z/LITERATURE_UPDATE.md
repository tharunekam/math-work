# Erdős 647: current analytic literature and the remaining threshold

Reviewed on 2026-12-04 UTC. None of the sources below supplies a full proof or
disproof of the exact root in this worker's development.

## A finite kernel certificate already exists

Ibrahim Mian and Shayaan Siddique,
[A Kernel-Checked Exclusion Certificate for Erdős Problem 647](https://arxiv.org/abs/2608.17880),
submitted 18 August 2026, report a Lean-kernel exclusion through `10^9`, with
the three standard axioms. Their abstract describes a chain of 6,685,922
factorization witnesses, independently generated and replayed. It also explains
that an earlier whole-problem domination-interval claim was withdrawn because
of an unproved asymptotic step. This is a reported external result; this worker
has not rebuilt that project. Repeating a smaller finite exclusion would not
advance the outstanding root obligation.

## Recent uniform upper bounds retain the wrong constant or exponent

Cheuk Fung Lau,
[On the Number of Prime Factors of Consecutive Integers, v3](https://arxiv.org/pdf/2604.15042),
revised 13 October 2026, proves in Theorem 1.3 that some absolute `C>0`
permits infinitely many endpoints with
`omega(n-k) <= Omega(n-k) <= C log k` for every `1<k<n`.
The paper's forward-shift corollary gives a polynomial divisor-count bound.
Its Section 7 presents explicit conjectural short-interval assertions and
derives conditional lower bounds with exponent slack.

The elementary inference `tau(m) <= 2^Omega(m)` turns the backward bound
into `tau(n-k) <= k^(C log 2)`. An unspecified constant does not imply the
exact budget `k+2`. The conditional exponent-slack assertions also do not
settle that precise linear threshold.

There is an additional elementary loss in replacing the divisor count with
`2^Omega`: at the known endpoint 24 and shift 4, `20=2^2*5` has six divisors
but `2^Omega(20)=8`. Thus a proof that uses this upper bound indiscriminately
can discard even a genuine endpoint. A viable refinement would need to
retain the small-prime exponents, or work with the exact additive quantity
`log tau(m) = sum_p log(v_p(m)+1)`. No such refinement sufficient for the root
has been proved here.

## Averages do not settle every endpoint

P. Erdős and R. R. Hall,
[Values of the Divisor Function on Short Intervals](https://users.renyi.hu/~p_erdos/1980-46.pdf),
study averages of local maxima and minima. Their Theorem 1 averages the
window maximum over the starting endpoint. It is not a lower bound for
every individual window. Consequently it cannot be substituted into this
worker's unproved eventual uniform mass-excess hypothesis.

## Consequence for this worker

The exact mass reduction, finite and adaptive divisor-test limitations,
and descent countermodels describe what a global argument must overcome.
They do not prove the missing uniform estimate or produce an actual witness.
The remaining research should target divisors that grow with the endpoint,
their interactions across shifts, and estimates retaining the exact
prime-power contribution. A statement of that missing estimate remains a
hypothesis until independently proved.
