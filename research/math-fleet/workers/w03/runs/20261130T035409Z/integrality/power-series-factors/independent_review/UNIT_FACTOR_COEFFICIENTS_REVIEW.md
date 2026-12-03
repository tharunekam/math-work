# Unit-factor coefficient table review

Verdict: **PASS for the new ordinary proof, exact statement scope, and literal guard**, subject to native elaboration of the frozen components. The reviewer did not author or edit this tail.

Repository: `tharunekam/open-math-agents` only. Reviewer: `/root/github_triage`.

## Frozen inputs and role disclosure

Source `UnitFactorCoefficientsTail.lean`: 2,745 bytes, SHA256 `9ac08fc6f2037dfa66b96fb8897a272800f0d7408c7b8132c1892ded8cc31746`, Git blob `e71e2ea9bb023f1ef4b402e00a97d597dbb1b5bb`.

Guard `UnitFactorCoefficientsGuard.lean`: 484 bytes, SHA256 `585c643f8402a845be4b704b0156b9ec58cdca66e39d1328606ecb3bb7877070`, Git blob `af58eb507b63eeed609630c35f07ee25bfe448d2`.

Both manifest entries match their lengths and hashes. This reviewer authored the separate geometric-inverse dependency, SHA256 `4e21f7d071758a3c7ac44ada09af2543367539ee0d36a5d43b9741a95b90e7aa`. That dependency was independently reviewed by `/root`, recorded in `GEOMETRIC_INVERSE_REVIEW.json`; this report does not self-certify it. The present review independently checks the root-authored three-case composition and its literal guard, taking that separately reviewed dependency at its exact stated interface.

## Statement and proof

The theorem takes natural e,n,k, positive e, k at most n, and an integer z constrained by the explicit disjunction z=-1 or z=0 or z=1. It identifies the degree-k coefficient of the actual integral power-series unit oneSubPowUnit(e) raised to integer z with the coefficient of the finite polynomial factor having table factorCoeff(z,j). It neither extends the table to arbitrary integer exponents nor changes the coefficient ring.

For z=-1, integer exponentiation is the actual unit inverse. The geometric-inverse lemma applies because the positive-e unit value is exactly 1-X^e. The existing table theorem factorCoeff(-1,j)=1 supplies precisely the finite geometric sum at every multiplicity, including zero.

For z=0, the unit power is one. At k=0 both sides are one. At positive k not divisible by e, the finite factor coefficient is zero. At positive divisible k, the quotient k/e is positive, so the table at z=0 is zero. The natural quotient positivity follows from positive k and e dividing k, which imply e at most k, together with positive e.

For z=1, the unit value is 1-X^e. The degree-zero coefficient is one and the degree-e coefficient is minus one. The remaining degrees have coefficient zero. In a positive divisible degree other than e, the quotient is positive and cannot equal one, because e*(k/e)=k would then force k=e. This is exactly the zero branch of factorCoeff(1,j). The proof keeps the cases k=0, k=e, divisible remainder, and nondivisible remainder distinct.

The table definition was checked in the exact embedded PartitionAlgebra component: multiplicity zero gives one for every z; exponent -1 gives one; exponent 1 at multiplicity one gives minus one; all remaining entries give zero. The negated Möbius exponent therefore has the intended reciprocal factor behavior. No global cyclotomic product identity is assumed here.

## Boundary and guard checks

The positive-e hypothesis is retained and needed for the unit value and degree table. Cutoff n=0 is valid, with k=0. If e>n, only the constant coefficient appears within the cutoff. The original bound k<=n is inclusive. The exponent disjunction is present in the guard and has the same three branches; there is no implicit claim for z outside that set.

The single raw example repeats the complete root-qualified power-series unit, integer power, coefficient table, finite polynomial sum, and all assumptions. There is no import, namespace switch, custom theorem-type alias, axiom, placeholder, or executable directive in the guard.

Current official APIs confirm the argument order of Nat.div_pos and Nat.le_of_dvd used for quotient positivity. The documented PowerSeries.coeff_one and PowerSeries.coeff_X_pow tests have the orientations used by the case splits. The exact pinned compiler remains authoritative for tactic simplification and coercion elaboration.

Primary API references:

- https://leanprover-community.github.io/mathlib4_docs/Init/Data/Nat/Div/Lemmas.html#Nat.div_pos
- https://leanprover-community.github.io/mathlib4_docs/Init/Data/Nat/Dvd.html#Nat.le_of_dvd
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/PowerSeries/Basic.html#PowerSeries.coeff_one
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/PowerSeries/Basic.html#PowerSeries.coeff_X_pow

## Scope

This proves a per-factor coefficient interface at the three Möbius exponent values. Assembly into cyclotomic coefficients still needs the exact divisor product, cutoff, reindexing, and large-prime sign bridge. There is no kernel verdict, full integrality-conjunct verdict, nonnegativity proof, or catalog-target acceptance in this review.
