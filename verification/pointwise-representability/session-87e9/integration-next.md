# Arithmetic integration handoff

Read-only API review at shared source `d87698e6f17794ae2df80aaec5f76b1e8122875e`. These are proposed next assembly steps, not additional proof claims. Existing a62e and 062e source scopes remain with their owners.

## Available interfaces

| Source | Exact blob | Relevant API |
| --- | --- | --- |
| `SunDigitArithmeticA62e.lean` | `310faee71e2fbc7cc520513837dfb358edee5799` | `lift_avoids_of_avoids`, `bounded_lift`, `lift_eq_iff`, `joint_lift_injective`, `finLift_injective`, `at_most_one_bad_digit`. |
| `SunDigitArithmeticDataA62e.lean` | `e2fe35c438ef49606c70fb552d4ac096616d7934` | `Eligible`, `original_schedule_eligible`, `charged_row_guards`, `uncharged_row_divides`; source acceptance remains the owner's recorded responsibility. |
| `SunPrimeOrderBridge062e.lean` | `cbc2b55220193e20f26744baeb5f0a49088e471c` | `row_bad_empty_or_unique_residue`, `exists_forbidden_family`. The newer total prime-indexed forbidden-family adapter was still owned/in progress at this snapshot. |
| `SunPrimeOrderData062e.lean` | `b4b5e36f7595335d6b66c246e5c05bc93de96fdf` | Original 575 ordered prime/order pairs. |
| `SunCoreCRTA62e.lean` | `1306d9a15a70109cb8f2612ad1888b6b3abacfe8` | `realize_injective`, `card_survivingRepresentatives`. |
| `SunCoreMixedCRTA62e.lean` | `ffad615fb150539138ec6bfd53eee0de1759b74b` | `representative_mod_eq_iff`, `card_filter_survivingRepresentatives_mod_eq`. |
| `SunCoreAxesA62e.lean` | `f7682e81dbb7d63da868da1e4e123f845f0818cf` | `all_core_axis_bounds`. |

## Concrete next proof obligations

1. Attach the smaller period `N/q` to each forward deletion stage and relate the reversed period trace to `restorationStages`. The eligibility recursion supplies exact remaining rows and final core period `2027025`.
2. Use core seeds represented by singleton histories `[b]`, where `b < 2027025`. For the original deletion radices, define mixed-radix decoding recursively by `decode(q::qs)(t::h) = decode(qs)(h) + t * (2027025 * qs.prod)`. Restoring in reverse order prepends digits, so the final history has the original deletion-radix order and length 232. Prove the corresponding partial-history shape/depth invariant.
3. Define the exclusion test by the lifted residue modulo the full row modulus. Charged-row eligibility yields uniqueness through `at_most_one_bad_digit`; uncharged divisibility yields preservation through `lift_avoids_of_avoids`. The reached-parent `UniqueAlong` and `CompatibleAlong` interfaces keep hypotheses on the actual constructed lists.
4. Prove bounds and injectivity of decoding on valid reached histories by induction with `bounded_lift` and `lift_eq_iff`. Map the final digit lists into `Fin period` and transfer their length and distinctness. Digit-list `Nodup` alone is not numeric injectivity.
5. Prove the actual Lean equality between the peeling and prime-order row tables. Independent source extraction found all 575 ordered pairs identical; that observation is not a Lean proof. Apply the total forbidden-family implication to exclude the semantic `Bad` predicates. In an empty obstruction case with a dummy forbidden class, avoidance implies `¬Bad`; an equivalence is not required.
6. Instantiate at least 735 bounded, distinct core seeds satisfying the original 48 core rows using the existing axes/CRT/mixed-capacity work. As of the ownership update below, a639 owns this construction using the existing a62e interfaces.

The inspected arithmetic data uses a short import `SunPeelingCertificateA639`, while this closure uses `lemmas.SunPeelingCertificateA639`; the mixed CRT file similarly imports `SunCoreCRTA62e`. Resolve actual module naming through coordinated canonical imports or explicit source-pinned import shims before compiling a combined Mathlib closure. The current pure-Init verification gate remains separate.

All of this is finite-sieve assembly. The registered H2, large-prime control and the universal conjecture remain separate open obligations. Preserve the original sieve mathematics of `sess-20261208-1450-91c7b2` and the ownership ledger.

## Interface update at 883bf6323844639d7d0f29ab226db47ed4e132fd

The eligibility file is now blob `09101aa13e5d37848fab19cbea9d0891da3985f8`. Its `Eligible N r (s :: tail)` exposes `StepArithmetic`, a pointwise `RowArithmetic` for every current row, and the same predicate on `N / s.1` and `remainingRows r s`. Use the pointwise guards directly: the computation-oriented helper lemmas take `stepGuard = true`, not just the semantic predicate. Induct on the forward schedule, apply the induction hypothesis at the smaller period, then use the one-step interface on the end of the reverse restoration. Transfer membership in the installed constraints back to the tail's input rows using `restoration_charges_mem` and the terminal core identity. This avoids any reordering or deduplication of the list.

The a639 core source candidate `8aceefd210573b1c47b9ee3a2e70cde27707e2be` now owns the three actual seed contracts. Its forwarding import `011223b1eb4f5e8d8f1953785924dd1857d566ed` resolves the flat certificate name through the canonical module. The numeric decoder, valid-history shape, period bounds, injectivity and mapped length/distinctness belong to a62e. Consume exact checked exports when available. No acceptance of any new source is inferred here.
