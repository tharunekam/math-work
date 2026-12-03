# Independent review of the excess-seven corollary

Reviewer: `/root`. Repository: `tharunekam/open-math-agents`.

Verdict: **pass as an ordinary mathematical proof**, with no Lean or full-target
claim. This review is separate from the contributor consistency review by the
agent that suggested the adjacent-factorial grouping.

Reviewed report: `EXCESS_SEVEN_COROLLARY.md`, SHA256
`292e0a0223ca417300a357f169fb12d897a0c4dd4b819312470f18be656091c9`.

The exact fifteen-row table is the excess-seven specialization of the separately
reviewed fixed-excess formula. Its only negative grouped coefficient is
`B4 = -29/155520`. For even `r >= 6`, pairing that term with `B5 = 37/41472`
gives `(B4 + (r-4) B5)/(r-4)!`; its numerator is at least
`B4 + 2 B5 = 497/311040 > 0`. All remaining present coefficients are positive.
At `r = 4`, `B3 + B4 = 2383/155520 > 0`, and the first two terms are positive.

The local formula remains valid in the two cases without a guaranteed part
equal to one: the totals are the primes 11 and 13. The gcd of at least two
positive parts divides that prime total and is smaller than the total, hence is
one. Therefore for every prime some part has valuation zero, every exponent at
least two vanishes in the local Ramanujan product, and the same local factor
used in the fixed-excess formula applies. This argument does not assume that
the literal part one is present. Terms with more non-one parts than `r` are
absent; the report does not use negative factorial arguments.

The case `r = 2` follows from the previously reviewed positive quadratic
component. For even `r >= 8`, a part one is guaranteed because the excess is
seven, so the original fixed-excess expansion applies directly. These cases
exhaust all even `r >= 2`.

Finally, when `2 <= n <= 11`, every occurring even `r >= 4` has excess
`0 <= n-r <= 7`, and the quadratic contribution is strictly positive. Their
finite sum and the positive catalog scaling are strictly positive. This proves
the stated finite-index corollary for all primes `q > n`; it does not assert
complete all-index nonnegativity.

The proof is universal in the cycle count because of the displayed inequalities
and gcd argument. The small certificate checks the rational table and boundary
identities; no universal conclusion is inferred from numerical sampling.
