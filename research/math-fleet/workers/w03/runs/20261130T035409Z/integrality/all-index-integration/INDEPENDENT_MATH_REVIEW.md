# Independent mathematical review of the general integrality composition

Reviewer: `/root/integrality_review`. Author of the reviewed composition: `/root`. I did not edit the composition or its guard. I authored the coefficient-bridge dependency, which has a separate independent review by `/root/github_triage`; this review is not an independent re-review of that authored dependency.

**Verdict: PASS for the ordinary mathematical statement, composition, and exact guard scope. Native Lean acceptance remains pending.** The reviewed source/guard hashes are fixed below.

## Exact reviewed files

- `GeneralIntegralityTail.lean`: SHA256 `d7ebc6c8acee0873609f25df906540eb55fb638cd3c5a08444bd0e07d5dd82a4`, git blob `fc02842c05778702d9775f11343038ae572c63ce`.
- `GeneralIntegralityGuard.lean`: SHA256 `0d85571e2ddc71a1d875ac3483e68729279de343bb8900f27e5933039e8b89ba`, git blob `2c6b70307239e85777ae0fc69ad7e85f90ed0e50`.

Both public declarations assume positive \(M\), \(n\ge5\), divisibility of \(M\) by every odd prime at most \(n\), and a prime \(q>n\) with \(q\nmid M\).

The first conclusion is evenness of the literal integer numerator

\[
N=\sum_{d\mid M}\frac{M}{d}
\bigl([X^n]\Phi_d+[X^n]\Phi_{dq}\bigr).
\]

Here \(M/d\) in the Lean sum is natural-number division followed by integer casting; because every summand index divides \(M\), it is the exact quotient.

The second conclusion is existence of an integer equal to the literal rational expression

\[
M\sum_{d\mid M}
\frac{[X^n]\Phi_d+[X^n]\Phi_{dq}}{2d}.
\]

No coefficient formula, parity conclusion, reciprocal assertion, special prime occurring to exponent one, or assumption \(4\mid M\) is present as an input hypothesis.

## Checked proof chain

1. If \(d\in M.\mathrm{divisors}\), then \(d>0\) and \(d\mid M\). If \(q\mid d\), transitivity would contradict \(q\nmid M\). These are precisely the positivity and prime-exclusion premises needed by the pair coefficient theorem. The bound \(n\ge5\) supplies its weaker bound \(n\ge2\).

2. The pair theorem replaces the actual coefficient sum by the finite products with exponents \(\nu_d(e)\) and \(-\nu_d(e)\). The local abbreviation `P` is expanded only to these explicit polynomials. `Polynomial.coeff_add` converts the coefficient of their sum to the intended sum of coefficients in the comparison. The exceptional first cyclotomic polynomial is already handled by the coefficient bridge for degrees at least two.

3. Applying this equality term by term preserves the exact weight \((M/d: \mathbb Z)\). Therefore the already defined finite-product parity conclusion transfers to \(N\). Its modulus/prime-cover hypotheses are exactly those supplied; no stronger even-index hypothesis is added.

4. `even_iff_two_dvd` changes `Even N` to the required integer divisibility \(2\mid N\). The unfolded definition of `weightedNumerator` is literally the same weighted sum, so no conversion or approximation occurs.

5. The reused normalization theorem proves \(2\,\mathrm{weightedAverage}=N\), using the exact quotient identity on divisors. Its consequence `weightedAverage_is_int_of_even_numerator` therefore supplies an integer witness.

6. The reused coefficient base-change identity identifies rational cyclotomic coefficients with casts of the integer coefficients. The reused rational-average identity has the direction needed to compose with the integer witness equality. The final `.trans hz` consequently concludes the literal rational statement in the guard.

The two guards reproduce these universal statements directly and call the corresponding root-qualified declarations. They do not hide the conclusion behind a custom predicate or assume the result in a hypothesis.

## Reused primary-source identities checked at exact pins

The public GitHub connector returned the following exact blobs, agreeing with the author's manifest:

- [w07 WeightedNormalization.lean at e4a884b2](https://github.com/tharunekam/open-math-agents/blob/e4a884b2acd629840d40532801c87c9a497bd891/research/math-fleet/workers/w07/verification/WeightedNormalization.lean), blob `1b027e6c4c3b5e5211b68415592bf1b8413f1df2`. I read `weightedAverage`, `weightedNumerator`, `two_mul_weightedAverage`, and `weightedAverage_is_int_of_even_numerator`.
- [w10 RationalIntegrationTail.lean at 4b975a94](https://github.com/tharunekam/open-math-agents/blob/4b975a949271ed3f354c75fb25891e224b587d54/research/math-fleet/workers/w10/runs/20261130T040152Z/helper-checks/a086811/batch4/RationalIntegrationTail.lean), blob `7b89acc77a975335b1b209152543bca70325e868`. Only `cyclotomic_coeff_rat_eq_int_cast` and `cyclotomic_average_eq_weightedAverage` are used. The file's later theorem with the special even-index pairing hypotheses is not invoked.

## Elaboration assessment and limits

The argument orientations, namespaces, and source-level contracts match the exact dependency definitions. The local polynomial abbreviation and `simpa only` expansions introduce no altered mathematical expression. No concrete elaboration defect was found in this composition. This statement is a source review, not a compiler result; tactic acceptance, literal guard checking, and dependency axiom reports must still come from the actual pinned run.

Primorial specialization and indices two, three, and four are outside these two declarations. Nonnegativity is also outside their conclusions. This review makes no whole-target or novelty claim.
