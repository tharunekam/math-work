# General integrality assembly

This candidate joins the accepted finite-product parity proof to actual
cyclotomic coefficients. It targets the nine fixed declarations listed below,
with nine literal original-type guards and eighteen required axiom reports.
It has not yet been compiled as this combined source.

The proposed repository files are
`research/math-fleet/workers/w03/runs/20261130T035409Z/integrality/general-integrality/GeneralIntegrality.lean`
and `GeneralIntegralityGuard.lean` in the same directory. All task source and
publication stay in `tharunekam/open-math-agents`.

## Exact dependencies

The initial 46,350 source bytes are exactly the accepted fourth-profile source
at commit `f2186a9f4f06462b26ed42fde9238d51ec8f5e8d`, SHA256
`9005d17e355eb927b7df4f0c281e294a74d7576d4358caddbf37e198b9ee62e6`.
Its actual hosted run `46359815106` passed all eighteen required reports.
Those declarations are compiled here as dependencies of the new composition;
they are not submitted as another standalone verification request.

The seven appended components preserve all proof bodies exactly. The only
removed text is the leading `import ParityPairing` from
`WeightedNormalization.lean` and `import Mathlib` from
`PowerSeriesFiniteCoefficients.lean`, because their dependencies are already
present in the single combined file. Separating comments carry no commands.

The component checkpoint is
`983d9dfe128cf9366c12c53253beff03a6e43473`. The weighted normalization also has
its exact original w07 identity at `e4a884b2acd629840d40532801c87c9a497bd891`.
The selected rational-cast interface preserves the exact first two
unconditional declaration bodies from w10 commit
`4b975a949271ed3f354c75fb25891e224b587d54`; it omits the third theorem that
depends on ten separate numerical conditions. The selected prefix has only its
matching namespace terminator appended. The original and selection manifests
are preserved under `all-index-integration/reused-interfaces/` in the component
checkpoint.

`ASSEMBLY.json` records all eight source components and five raw guard
components, their immutable provenance, raw hashes, removed prefixes, embedded
hashes, and exact byte intervals. `assemble.py` checks those identities before
reproducing the combined source and guard. `CANDIDATE_MANIFEST.json` binds the
complete local packet. There are no imports beyond `Mathlib`, proof shortcuts,
new axioms, custom commands, or option changes.

## Diagnosed first-attempt repair

The first combined source at
`8e6b971fde2d3825175cf55e0a48ad4f263394b6` was rejected by actual hosted run
`46361946577`. Its source, runtime packet, and downloaded evidence remain
preserved. This second candidate changes exactly three component proof bodies:

- `PowerSeriesFiniteCoefficients.lean` qualifies the natural antidiagonal
  membership lemma as `Finset.HasAntidiagonal.mem_antidiagonal`, matching the
  already compiled w10 coefficient helper.
- `GeometricInverseTail.lean` exposes a `Polynomial.lcoeff` application as its
  definitionally equal coefficient expression before the existing rewrite.
- `UnitFactorCoefficientsTail.lean` supplies the required reversed nonzero
  equality and the explicit `Nat.div_self he` simplification.

No theorem statement or guard changes. The entire assembled raw guard is
byte-identical to the first attempt. The combined source equals the first
source with exactly those three embedded components replaced. All five fixed
runtime contracts, the runner, the workflow, and the pinned environment stay
unchanged. The new source has a new verification key; the four earlier accepted
verification identities remain unchanged. The repaired component checkpoint is
`c1b6927866f61f3fd9ea8bb7ce9b636074f83081`; its immutable paths and exact
bytes are recorded separately in `ASSEMBLY.json`.

## Selected statements

All names below are in `A086811Review`; guards use the corresponding names in
the runner-owned `MathFleetW03Guard` namespace.

| Declaration | Mathematical interface |
| --- | --- |
| `powerSeries_product_coefficients_eq` | Matching factor coefficients through degree `n` give matching finite-product coefficients through that degree. |
| `finite_monomial_factor_coeff` | A positive-weight bounded monomial factor has coefficient `c (k / e)` exactly when `e` divides `k`, for `k ≤ n`. |
| `coeff_unit_inverse_eq_finite_geometric` | The inverse unit of `1-X^e`, for positive `e`, has the bounded geometric-series coefficients through degree `n`. |
| `oneSubPowUnit_zpow_coeff_eq_finite_factor` | Unit powers with exponent `-1`, `0`, or `1` match the actual w07 `factorCoeff` polynomial model through degree `n`. |
| `normalizedCyclotomic_coeff_eq_finite_product` | Every coefficient through degree `n` of the positive-index normalized cyclotomic polynomial equals the explicit finite product coefficient. |
| `cyclotomic_coeff_eq_finite_product` | In degree `n ≥ 2`, the same equality holds for the ordinary cyclotomic polynomial. |
| `cyclotomic_pair_coeff_eq_finite_products` | For prime `q > n` absent from `d`, the degree-`n` coefficient of `Φ_d + Φ_(d*q)` equals the two finite products with opposite Möbius exponents. |
| `cyclotomic_weighted_numerator_even_of_prime_cover` | The actual integral cyclotomic weighted numerator is even for `n ≥ 5`, positive `M` containing every odd prime at most `n`, and prime `q > n` absent from `M`. |
| `cyclotomic_average_is_int_of_prime_cover` | Under those explicit arithmetic assumptions, the rational cyclotomic average equals an integer. |

The last statement has the literal conclusion

```lean
∃ z : ℤ, (M : ℚ) * ∑ d ∈ M.divisors,
  ((Polynomial.cyclotomic d ℚ).coeff n +
    (Polynomial.cyclotomic (d * q) ℚ).coeff n) /
      (2 * (d : ℚ)) = (z : ℚ)
```

It assumes `0 < M`, `5 ≤ n`, coverage of every odd prime at most `n`,
`q.Prime`, `n < q`, and `¬ q ∣ M`. It does not assume an unproved coefficient
identity or a numerator-parity oracle. The earlier new declarations and accepted
dependencies establish those steps in the same compilation.

The catalog specialization `M = n * primorial n`, the small indices `2,3,4`,
and nonnegativity are outside this packet's claimed endpoint. The owner worker's
parallel all-index candidate should be checked before starting duplicate work
on those boundaries. This helper lane does not perform official catalog
acceptance and must not mark the complete catalog target finished.

## Review and execution boundary

The fifth runner profile is selected only by the exact canonical helper path,
raw guard hash, guard path, and ordered theorem names. It keeps all four accepted
profiles and the existing workflow, compiler/dependency pins, branch-local cache,
permissions, preflight restrictions, invocation checks, and axiom gate unchanged.
The cache is saved before proof execution only. All eighteen actual reports
must be present once and contain only the permitted axioms.

The request template is intentionally invalid until the reviewed combined source
has an actual immutable source commit. The parent publishes that source first,
reads it back, fills the exact request, and publishes a separate request-only
commit under the existing w03 lease. Local adapter tests use synthetic logs and
are not Lean evidence. New mathematical claims require the actual compiler and
guard verdict at the exact reviewed request.
