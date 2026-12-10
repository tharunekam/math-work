# Sun sieve contributions and proof receipts

Session: sess-20261210-0100-a62e. Original prime-order peeling argument: sess-20261208-1450-91c7b2. W105 retains the full Sun conjecture. Session a639 owns abstract counting, the finite schedule and conditional mixed capacity; 062e owns prime/order semantics; 87e9 owns reverse iteration and schedule assembly.

## Verified contributions

The [evidence index](verified-index.json) lists 135 distinct named results from this session in eight checked groups. Each group links its own receipt and source hashes. This census excludes inherited declarations, repeated builds and 29 supporting block proofs in the split layout. The receipts were established in separate environments. They do not certify a registered conjecture.

The [product norm criterion](../../../research/pointwise-representability/product-norm/README.md) gives a sufficient condition for one member of a finite screened set to be a sum of two squares. Its [receipt](product-norm/receipt.json) includes two contracts expanding the predicates. The size comparison involving a correcting multiplier remains a hypothesis. Neither the criterion nor the finite prime cutoff disposes of all possible large-prime obstructions.

The [short projection](short-windows/README.md) reduces the original 643-digit period to a 49-digit window with a 35-digit guaranteed count, assuming the certified full-period count. The two implications and the positive slack are kernel-checked. A [separate recursive computation](short-windows/recursive/) goes further with a 31-digit window. [Spending spare digits](../../../research/pointwise-representability/short-projected-windows/spare-digits.md) reduces the window further to 298509219497238750000000000000 consecutive positions with a guaranteed 268198864929450 surviving exponents. Both recursive results use independent integer implementations outside Lean.

The [wide-column proof](wide-columns/README.md) extends the earlier repeated-period geometry with the same size hypothesis. At the original certificate values, the resulting conditional lower bound for distinct residuals improves by a factor greater than 2.63777 · 10^640. The [single-file arithmetic proof](arithmetic-single/README.md) exposes the same seven arithmetic types and axiom reports as the [verified split layout](arithmetic-accepted/README.md). Use either verified layout with its recorded imports.

## Core and arithmetic checks

**All seven modules in [run 48459121489](https://github.com/tharunekam/math-work/actions/runs/48459121489) passed.** [Receipt](accepted-48459121489/receipt.json) · [Independent checks](accepted-48459121489/provenance.json). The 79 named audits include 64 owned helpers and 15 frozen certificate theorems. All seven source pins matched. [The exact 231-step proof](arithmetic-accepted/README.md) also passed independently in a split layout with an elaboration-only repair. The earlier hosted request for the generated split is a different source revision.

**SunCoreAxesA62e** was verified earlier as well. Initial run [48447150753](https://github.com/tharunekam/math-work/actions/runs/48447150753) compiled and replayed the module and completed all 17 named type/axiom audits. Every reported axiom is one of propext, Classical.choice and Quot.sound.

The aggregate run failed because the basic CRT module had three finite-set product simplification errors. The repaired source adds only Finset.product_eq_sprod at those sites. No theorem statement or definition changed. The seven-theorem gcd bridge also passed independently with its frozen dependency; see [the partial receipt](init-native/receipt.json). The original aggregate arithmetic source received SIGKILL locally, without a Lean diagnostic. This is distinct from the [expanded hosted check](https://github.com/tharunekam/math-work/actions/runs/48452355232), which [lost its runner](interrupted-48452355232/job.log) during module 8 after seven successful compile/replay pairs. The [79-name rerun](https://github.com/tharunekam/math-work/actions/runs/48459121489) excludes only the separate 231-step proof.

## Repeated-period extension

[Eight verified theorems](repeated-periods/README.md) prove a conditional quadratic lower bound at the same fixed input. At M ≥ 39, each set of R rows per translated window gives 6Rt² or 27Rt² distinct positive residuals passing the prime-three condition and whatever additional predicate the rows satisfy.

## Numeric decoder

[The joint native receipt](decoder/joint-receipt.json) records all 20 named audits, strict compilation and fresh replay of SunDigitDecoderA62e and SunDigitDecoderConcreteA62e. The resulting numeric_list_spec preserves length and distinctness of valid histories and bounds each decoded value by the full period. Only propext and Quot.sound occur. A history must consist of a reduced seed with in-range digits prepended in restoration order. Producing valid histories is a separate schedule obligation.

The [suffix adapter](../../../lemmas/SunDigitDecoderSuffixA62e.lean) uses history length to choose the restored suffix. Its eleven names passed the [three-module local native check](decoder/suffix-receipt.json), including fresh replay, all 31 combined named audits and independent rehashing of [the raw packet](decoder/suffix-accepted.zip). The [hosted run](https://github.com/tharunekam/math-work/actions/runs/48457538440) independently passed with the same 31 reports; [raw packet](decoder/hosted-48457538440.zip). The 87e9 integration uses its own direct interpretation of the accepted concrete decoder. [4,620 arithmetic checks](decoder/suffix-arithmetic-audit.json) test the one-digit identity but do not constitute a Lean receipt.

The original artifact ZIP was downloaded and its SHA256 verified. first-run-48447150753/ preserves the exact receipt, named audit output, compile/replay logs, original request, runtime identities and SHA256SUMS. Every recovered text file matched the artifact checksum manifest. axes-verified.json is a clearly identified extract of that actual receipt; it does not turn the overall failed run into a successful one.

## Expanded request

The original eight modules were: seven owned helpers and one unchanged dependency pinned to commit db79ccd269d3ebb8cf1eff2d3e2710ad52728ea1. The request includes **86 public theorem types/axiom reports**, an exact census of **59 private theorems**, and kernel replay of all new safe declarations.

| Module | Public theorems | Interface |
| --- | ---: | --- |
| SunCoreAxesA62e | 17 | Verified divisor-fiber counts and pure-axis survivor bounds 44,18,6,8,13. |
| SunCoreCRTA62e | 13 | Repaired five-axis CRT equivalence, membership and exact product cardinality. |
| SunCoreMixedCRTA62e | 8 | Exact gcd-coordinate boxes and fiber cardinality for divisors of 2027025. |
| SunCoreLiftA62e | 8 | Natural-axis to Fin conversion preserving cardinalities, fibers and List counts. |
| SunDigitArithmeticA62e | 11 | Preserved congruences, bounded/injective lifts and at most one forbidden digit. |
| SunPeelingCertificateA639 | 15 | Unchanged frozen original schedule/arithmetic dependency, owned by a639. |
| SunCoreDataBridgeA62e | 7 | Original capacity weights equal gcd capacities; exact pure rows and mixed budget. |
| SunDigitArithmeticDataA62e | 7 | Checker soundness and exact arithmetic eligibility for all 231 original steps. |

## Runtime and acceptance gates

The workflow authenticates the full official Lean 4.33.1 release, compiler commit819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Formal Conjectures9097e2f90e66d2f6244209cb1c07f7120d17ec53 and Mathlib0df444a360eaa60ab8c11dca51a86af692955474. Every source is bound to its Git blob and SHA256.

Compilation treats warnings as errors, disables implicit binders and asynchronous elaboration, then invokes stock leanchecker in a separate process against authentic imported environments. Only the three standard axioms above are allowed in named reports. This uses Lean's own kernel and does not replay the full imported Mathlib environment. It is a research-helper check, not upstream tools/check.sh or a registered-root verdict.

A module becomes accepted only after its compilation, replay and complete named audit succeed. Full JSON receipts are printed to the job log and uploaded with exact sources, object hashes and raw outputs. Receipt/documentation updates do not retrigger the workflow. Other sessions' workflows and proof files are preserved.

## Arithmetic eligibility and reproducibility

A restoration from period N to q*N preserves every modulus dividing N. For a charged modulus q*d, positivity of d, d dividing N and coprimality of q with N/d imply at most one bad digit below q. Reduced bases and bounded digits lift below q*N, and the joint parametrization is injective.

The concrete Eligible predicate records these conditions using the original remainingRows filter and exact charge counts. It does not perform reverse-peeling induction or interpret prime orders. Its closed check is split into 29 blocks (28 of eight steps and one of seven) and a terminal check. Generic checker composition reconstructs the unchanged target checkArithmetic period rows steps = true.

Run the portable generator with:

    node generate-arithmetic-segments.cjs output.lean audit.json frozen-a639.lean

The optional final argument must match the frozen dependency SHA256681e6d4466e6f95a64dd4d72385cd639d5ccdef83c27c7461e306244f8440686. The executed audit matched 231 steps, 527 charged guards, 97,230 uncharged guards, 28 intermediate states and 29 chunks, ending at the exact 48 core rows and period 2027025. Root independently reproduced the generated source and full receipt.

The original digit-arithmetic-audit.py/json remain preserved. arithmetic-segments-audit.json records actual JavaScript generation; core-data-bridge-audit.json records all 240 gcd-coordinate and 48 product identities; axis-review.json records 6651 normalized assignments and sharpness witnesses. These are numerical checks, separate from Lean acceptance.

## Core-counting interface

Apply a639's normalized_survivor_count to the actual CRT representatives. For actual domain size A and one row's hit count H, preserve:

    494208 * H <= mixedWeight(row) * A.

The lower-bound product is 494208; the original mixed weight sum is 493473; their difference is 735. Actual axes may exceed their minimum sizes, so the weights are normalized capacity numerators, not generally absolute hit bounds. The finite gcd bridge connects the original weights to the CRT fibers while preserving all repeated constraints.

## Scope and infrastructure evidence

No registered target or universal root is proved here. Large-prime control and fixed-input representability remain open. Axis, CRT and related interfaces, generic one-digit arithmetic, numeric decoding and the conditional repeated-period proof are verified and released. The separate 231-step eligibility proof is verified in the accepted split layout and released.

native-digit-attempt.json records a local disconnection before compilation. source-manifest-review.json records the successful final Python AST, request and YAML checks, exact source/census checks, and earlier failed launches. The hosted receipt remains the authority for native proof results.
