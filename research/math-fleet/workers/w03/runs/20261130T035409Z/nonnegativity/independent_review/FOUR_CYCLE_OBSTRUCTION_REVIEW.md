# Independent review: a negative four-cycle redistribution group

## Verdict and scope

**PASS as an ordinary mathematical proof.** For every prime `p >= 5`, the sum of the contributions to `Q_{4,3p+1}` of all four-part partitions containing both a part `1` and a part `p` is strictly negative, with the stated explicit bound. This is an obstruction to redistribution confined to those two fixed parts. It does not assert that the full `Q_{4,3p+1}`, the full coefficient, or the catalog target is negative.

This reviewer did not author the report or certificate and made no changes to them. The review independently reconstructed the local sign recurrence, group enumeration, multiplicity weights, reciprocal-sum identity, and universal harmonic bound. The reviewer supplied the elementary harmonic estimate during discussion after independently checking the argument. Finite certificate examples support the arithmetic; the universal conclusion follows from the proof, not from a finite scan. No compiler result is claimed and no remote writes were made.

## Exact reviewed artifacts

All paths are relative to `nonnegativity-research/` in the same repository workstream.

| Artifact | SHA256 |
| --- | --- |
| `FOUR_CYCLE_REDISTRIBUTION_OBSTRUCTION.md` | `044487d27759473741cbf44a14f6c6404c31b008087b7dbabc8b85cf2e833f89` |
| `four_cycle_obstruction_certificate.py` | `3fde0e20f4900d13fbb59a83b236f87e73f0e86245950cda318ca01fb51bce35` |
| `four_cycle_obstruction_certificate.json` | `7aa393402c10e6484d85c118543c08d687c2138c5ca23c0c02164c630477001c` |

The finite weighted-divisor moment normalization is the one independently reviewed in `LOG_MOMENT_REDUCTION.md`, SHA256 `6fbc2791fe7355a791dbd7a049ad5f3facd587e774e6f16c4ae7950a03b0e17f`.

## Checked universal argument

For a four-part tuple, write `m` for the minimum valuation at a prime and `s` for the number of parts with a higher valuation. The minimum is attained, so `0 <= s <= 3`. The numerator of the local factor is

\[
N_{p,m,s}=p+(p-1)^4\sum_{t=0}^{m-1}p^{3t}
             +(-1)^s(p-1)^s p^{3m}.
\]

Direct algebra gives

\[
N_{p,m+1,s}=p^3N_{p,m,s}-(p-1)(4p^2-2p+1).
\]

The subtraction is positive for every prime. The stated classification follows: `s=0,2` is always positive; `s=1` has numerator `1` at `m=0` and `1-3p(p-1)^2<0` at `m=1`; `s=3,m=0` is positive only at `p=2`, while `s=3,m>=1` is negative even at `p=2` (first numerator `-5`). The recurrence propagates the negative cases. This classifies local factors; the sign of a full moment still requires taking the product of all local signs.

Every unordered partition in the stated group has a unique representation

\[
\lambda_a=(1,p,a,2p-a),\qquad 1\le a\le p.
\]

For `a<p`, exactly one part is divisible by `p`, so the factor there is `1/(p+1)`. At `2`, the two variable parts have equal parity and the fixed parts are odd, giving local factor `1`. At an odd prime other than `p`, at most one variable part is divisible: a common divisor of both divides `2p`. Those factors are `1` or `1/(ell+1)`. Consequently every such moment is positive and at most `1/(p+1)`.

The cycle weight for `2<=a<p` is `1/[p a(2p-a)]`. At `a=1`, the two identical ones contribute the additional factorial `2`; dropping that factorial only enlarges the positive upper bound. At `a=p`, the three identical `p` parts contribute `3!`, so its exact negative contribution is

\[
-\frac{(p-1)^3-p}{6p^3(p+1)}.
\]

The positive subtotal is at most

\[
\frac1{p(p+1)}\sum_{a=1}^{p-1}\frac1{a(2p-a)}
=\frac{pH_{2p-1}-1}{2p^3(p+1)}.
\]

The equality follows by partial fractions and deleting the midpoint from the complete reciprocal sum. For every integer `p>=5`,

\[
H_{2p-1}\le 1+\frac12+\frac{2p-3}{3}
=\frac{2p}{3}+\frac12\le p-1.
\]

Combining the two subtotals and collecting the numerator proves

\[
\Gamma_p\le
-\frac{p(p-1)(p-5)+2}{6p^3(p+1)}<0.
\]

All denominators are positive, including the boundary `p=5`; the numerator is at least `2`. The proof is uniform in the prime and in the allowed factorization of the variable parts.

## Checks and implications

The exact examples and their repeated-part denominators agree with the formulas: `Gamma_5=-7687/756000`, while the excluded prime gives `Gamma_3=53/12960>0`. The certificate's eight direct divisor-moment checks and 1,068 divisor products were inspected as finite supporting evidence; no broad or repeated scan was used to establish the theorem.

If `R_p` denotes the complementary contribution to the full `Q_{4,3p+1}`, then `Q_{4,3p+1}>=0` would require

\[
R_p\ge-\Gamma_p\ge
\frac{p(p-1)(p-5)+2}{6p^3(p+1)}.
\]

That requirement is correctly presented as an external-compensation obligation. It is not a proof of positivity or negativity of the complementary contribution. The report preserves this distinction throughout.
