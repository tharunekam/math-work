# Finite-product parity and normalized cyclotomic units: attempt 2

Project: `tharunekam/open-math-agents` only.

This standalone candidate combines two mathematical components needed by the
A086811 integrality proof. The first proves parity for explicit finite integer
polynomials. The second proves an exact Möbius product for normalized
cyclotomic polynomials in the group of integral formal-power-series units.
Their coefficient-truncation bridge remains separate. Neither component
claims nonnegativity or the full catalog statement.

The source and exact guard are prepared for one combined hosted check, with
nine source declarations and nine original-type guard declarations. There is
no local Lean compilation or new kernel result in this packet.

## Compiler-directed repair

Actual hosted run `46358384342` rejected the first combined source from
`e19fbbf7823065d24a1541126bd9a0b30024e905`. Its evidence is preserved separately.
This second attempt changes only the two components implicated by that log:

- The finite-coefficient proof replaces the unavailable identifier
  `Polynomial.coeff_monomial_apply` with the pinned release's
  `Polynomial.coeff_monomial`. The statements and coefficient guard are unchanged.
- The normalized-unit component supplies the missing symmetric nonzero fact,
  explicit normalization simplification, explicit inner product types, explicit
  unit-valued integer power before ambient coercion, and coefficient-one/X
  simplifications. It replaces costly elaboration in the divisor product with
  explicit intermediate identities. Its ambient-series statement and matching
  literal guard receive only the required explicit Units type annotation.

These repairs preserve the intended nine mathematical endpoints and hypotheses.
The indexed tails, accepted partition source, and the other eight guard examples
are unchanged. No additional axiom, execution command, `set_option`, or proof
budget exception is introduced. A fresh actual compiler result and all eighteen
allowed axiom reports remain mandatory.

## Exact assembly

`assemble.py` verifies each component's SHA-256 and Git blob before assembly.
It then checks each embedded byte range against the original component bytes.
`ASSEMBLY.json` records the source repository, immutable dependency commits,
original identities, removed import prefixes, embedded hashes, byte offsets,
and selected declarations. New tails are identified by their frozen bytes;
their combined immutable source commit is assigned only after publication.

| Order | Component | Treatment |
| --- | --- | --- |
| 1 | `PartitionContributionParity.lean` | The full accepted source is retained byte-for-byte, including its leading `import Mathlib`. |
| 2 | `FiniteCoefficientExpansion.lean` | Remove only its identical leading `import Mathlib` line. |
| 3 | `IndexedPartitionTail.lean` | Retain all bytes. |
| 4 | `FiniteProductParityTail.lean` | Retain all bytes. |
| 5 | `NormalizedCyclotomicUnits.lean` | Remove only its identical leading `import Mathlib` line. |

The accepted partition dependency is pinned at
`b8c823f7dd65c71dedaedf9b90aa5f4abb2044c9`, SHA-256
`572d07c0e9fab5196f0560efb17b1e2fa278637453d488216a417016beb27a0c`.
It passed actual run `46356228050` with its three source and three guard
reports. Its existing source retains the accepted weighted-divisor and
MissingOddPrime bodies, the pinned same-repository w07 contribution algebra,
and the verified Möbius quotient sign/vanishing lemmas.

The repaired finite-coefficient source has SHA-256
`008617d5051e9e4cdbe8c9e65d25b5a0028170eb571125737a848b8b1f17f4fc`.
The repaired normalized-unit source has SHA-256
`bc63dcc15b96b01f4630ab7b307aa319f4145cdf20c585ef27ac8c479a4119c5`.
Their actual immutable repair commit is
`da298770659cb7a3bd008fc5c3e59f0b42dc7c3f`, with both source/guard pairs in their
respective `attempt-2/` subdirectories. The final ASSEMBLY file records these
exact paths. Their independent
ordinary-mathematics and intended-type reviews remain separate from the fresh
compiler check required for these corrected bytes.

Source comments preserved from earlier components describe their status when
authored. The new run's evidence, rather than those historical comments,
determines its actual kernel outcome. Compiling accepted declarations as
dependencies of new work is not a separate unchanged-proof rerun.

The raw guard concatenates four unchanged component files, with one separating
newline: the two finite-coefficient examples, two indexed examples, the final
finite-product example, and four corrected normalized-unit examples. The
original standalone inspection guard with imports and print commands is not a
component. The corrected raw units guard has SHA-256
`2a28a611ef08d0607b6579a2b4c4602f032642c2207407fe108962af45af1e92`.

## Nine selected endpoints

All names below are in namespace `A086811Review`, in exact guard order.

| Declaration | Mathematical content |
| --- | --- |
| `coeff_prod_finite_monomial_sum` | Exact coefficient extraction for a finite product of bounded monomial sums. |
| `coeff_symmetrized_finite_product` | The corresponding bounded-tuple expansion for the sum of two products. |
| `symmetrizedContribution_filter_pos` | Multiplicity-zero indices contribute units in both signed products and may be removed. |
| `indexed_partition_contribution_weighted_sum_even` | Positive indexed weights, including repeats, and arbitrary natural multiplicities give an even weighted divisor sum when their total is at least five and the relevant odd primes divide the modulus. |
| `finite_product_coefficient_weighted_sum_even` | The exact degree-n finite-product coefficient endpoint with index `Fin n`, weights `i+1`, and multiplicity cutoff `n`. |
| `normalizedCyclotomicUnit_eq_moebius_product` | Exact finite Möbius product in the group of actual integral power-series units. |
| `normalizedCyclotomic_series_eq_moebius_product` | The same exact identity in the ambient integral power-series ring. |
| `normalizedCyclotomicUnit_coeff_eq` | Coefficients in degrees at least two agree with the original cyclotomic polynomial. |
| `oneSubPowUnit_coe_of_pos` | The elementary unit at a positive index has value `1 - X^e`. |

The indexed theorem retains distinct indices even when weights coincide. It
filters only zero multiplicities, applies MissingOddPrime to the positive
active products `w i * m i`, and uses their total to prove the active set is
nonempty. The accepted Möbius quotient lemmas supply the divisor pairing and
vanishing, and the accepted weighted-divisor theorem supplies parity.

The finite-product endpoint has no abstract expansion hypothesis. It directly
uses the exact coefficient theorem, applies indexed parity to every tuple whose
weighted degree is `n`, and treats every other tuple as zero. The existing w07
finite-sum closure interchanges the divisor and tuple sums.

The units component changes only the index-one cyclotomic polynomial to its
constant-one normalization. It constructs actual integral power-series units,
proves their divisor product, and uses Mathlib's multiplicative Möbius
inversion. The exact source and guards, including the index-one normalization
and natural-number quotients, are retained without editing proof bodies.

## Verification contract and remaining bridge

The fourth fixed verifier profile binds the exact helper path, complete ordered
nine-theorem list, original guard path, and original guard SHA-256/Git blob.
The unchanged runner machinery appends named copies of all nine guard examples
and requires all eighteen actual axiom reports with only `propext`,
`Classical.choice`, and `Quot.sound`. Source and guard bytes, immutable source
commit, actual compiler input, pinned runtime, process result, and evidence
provenance must all agree.

The next mathematical bridge must identify the normalized cyclotomic series
coefficient with the exact finite-product grid coefficient, including removal
of the external prime beyond the coefficient cutoff. These assembled results
do not assume or establish that remaining identity. All full-target,
integrality-conjunct, and nonnegativity result flags stay false.

Reproduce the assembly locally with `python assemble.py`. This reads only the
included exact components and writes the combined source, combined guard, and
assembly record. Root owns immutable publication and the subsequent one-commit
request. No workflow dispatch, remote write, or local compiler bootstrap is
performed by this script.
