# Independent root review of the positive excess strip

Reviewer: `/root`. Project repository: `tharunekam/open-math-agents`.

**Verdict: PASS for the stated ordinary mathematical theorem and its exact
arithmetic certificate.** The result is

\[
Q_{r,r+\delta}>0\quad(r\ge2\text{ even},\ 0\le\delta\le30),
\]

and, using the previously reviewed positive quadratic component,

\[
b(n,q)>0\quad(2\le n\le34,\ q>n\text{ prime}).
\]

This review does not claim Lean verification, novelty, positivity outside the
stated range, or acceptance of the full catalog conjunction.

## Mathematical scope checked

I read the complete frozen proof and the standalone arithmetic verifier. The
normalization is positive and removes the choice of admissible prime through
the already established reciprocal cyclotomic coefficient identity. The
moment expansion includes the multiplicity factorials exactly once.

For a fixed excess, subtracting one from every non-one part is a bijection
with excess partitions. When `r > delta`, at least one original part is one;
every prime then has minimum valuation zero. For even `r`, its local moment
depends only on the non-one parts and not on how many additional ones occur.
Primes dividing none of those parts contribute one. These facts justify the
fixed coefficients `B` despite the changing primorial cutoff.

Multiplication by `r!` gives a polynomial of degree at most `delta` in `r`.
The Newton identity with argument `r0 + 2t` is a polynomial identity. Positive
constant coefficient and nonnegative binomial-basis coefficients imply
positivity for every nonnegative integer `t`, covering the entire even tail.
It is not an inference from testing finitely many values of the tail.

For the remaining even `r`, the length-`r` stratum has no ones and must use
its actual local moments. The proof and verifier make that replacement
explicitly. The boundary formula and the tail exhaust every even `r >= 2`.
The zero-excess case is handled separately by `Q_(r,r) = 1/r!`.

The full-coefficient corollary through 34 uses the unconditional quadratic
theorem. Every other order is at least four and therefore has excess at most
30. Without that quadratic input, the strip alone gives the smaller range
through 32. This distinction is retained.

## Arithmetic replay

I independently ran the frozen standalone verifier against the frozen
certificate, writing a separate `ROOT_REPLAY_RESULT.json`. Its actual exit
code was zero. The replay reconstructs all `B` values using explicit finite
prime-power Ramanujan sums and a partition enumeration distinct from the
generator. It checks the Newton identities in the ordinary power basis,
instead of reusing the generator's forward-difference algorithm.

The replay verified all 30 excesses, all 495 strictly positive Newton
coefficients, and all 225 strictly positive actual boundary coefficients.
It reconstructs the no-one strata rather than substituting their generic
ones-present values. In particular, it includes the negative aggregate
correction at excess 30 and order four.

The standalone verifier was written by the theorem's author; I reviewed its
source and executed it independently. This report does not describe that
program as independently authored by me. The separate coordinator review
checks the ordinary argument and the certificate's detailed correction
records. Together the reviews cover both the infinite-family inference and
the finite exact arithmetic on which it rests.

## Exact bindings

| Artifact | SHA256 |
| --- | --- |
| Proof report | `dbc71b3d09266a5a5ee50710cabc9d25af4a6e846221132a0c2f7f271d1d8efa` |
| Exact certificate | `964c7476c77ee4388bb12450c39065ae9c9a10598f15ced750456ec9b277fb6a` |
| Standalone verifier | `d2fd6e5afe4b0385b83a84794e9a0383a8e4b8b9dee9cc7d8074ea1d19b0e2d0` |
| Root replay result | `e14aae421986c53e7b8fae2c01684478e34cc1364bf5279d1a5a7a85c6caf4ce` |
| Coordinator mathematical review | `61529b6d51771e24780acd2d9b2c1fb59c517f0436f3634247bd9baea23a55b4` |

The complete negative fourth-order component at index 106 has excess 102,
outside the proved strip. It remains a valid obstruction to any claim that
all even-order components are universally positive. General nonnegativity
requires additional reasoning.
