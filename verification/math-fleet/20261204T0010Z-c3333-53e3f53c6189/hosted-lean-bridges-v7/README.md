# Full bridge V7 — retained 191-report request

This request compiles all **twelve modules and 191 unique reports** with the frozen
Pattern V5 source. The eleven other module sources remain byte-for-byte equal to
those accepted in the successful portion of actual full V6. Their 165 reports are
retained, and **all 26 full Pattern reports remain required**. No public helper,
report name, or import is added or removed in this revision.

| Module | Required reports |
|---|---:|
| Geometry35 | 23 |
| Sinz35 | 7 |
| Encoding35 | 7 |
| Component35Review | 3 |
| Projection35Review | 8 |
| RegionEncoding35Review | 5 |
| ConcreteCatalog35Review | 11 |
| CounterGates35Review | 6 |
| PhysicalSymmetry35Review | 37 |
| BudgetNormalization35Review | 42 |
| PhysicalBudgetNormalization35Review | 16 |
| PatternNormalization35Review | 26 |
| **Total** | **191** |

Historical inventory accounting remains 53 original dependency reports plus
138 later bridge reports, including the two already required Pattern parity
helpers. This preserves all 189 original requirements and the same two additions.
The current outstanding source is the full Pattern module; its diagnostic copies
do not replace any full-module declaration.

## Frozen source repair

The requested source is exactly
`c3333-pattern-normalization-review-v5/PatternNormalization35Review.lean`,
38,818 bytes, SHA-256
`8e5d585dce3f77e009c2a351971c7aabe7458b30d4a4a513547603f92ff390f8`.
Its frozen manifest is
`52461165f3940f59ea19bdebb5f16881d51d1903f0bc42279b883c10b096ce9b`.

Relative to the full V4 source used by hosted V6, the candidate changes only
`transposeRows_parity`'s proof body and its historical status comment. The new
proof checks a local list Boolean certificate, then derives array equality by
symbolic extraction. All 26 public statements, definitions, literal catalog data,
other proof bodies, imports, source options, markers and axiom reports remain
unchanged. The exact two-edit construction and independent source review are
included as references. Hosted assembly makes no additional source edits.

## Actual evidence and its limits

Paired parity run **47284851292**, job **144878936372**, at
`c071ff6432afb9c87ad57b02fed38ec996c631ae` returned a false complete result.
Its 23,358-byte raw receipt has SHA-256
`4449a68568b0113068d2d3ea78e735b597d8251045335ca3c99443644d9d2a76`.
The baseline I prefix exited `-9` after 116.508 seconds, with memory-event counters
rising from zero to `max=7235`, `oom=66`, and `oom_kill=1`.

The independently scheduled candidate J prefix **compiled successfully** in
25.830 seconds and produced all four allowed-axiom reports. Its cumulative
memory-event counters were unchanged during its command; the prior I kill was
already present in J's starting counters. Geometry and PhysicalSymmetry also
passed. The partial audit therefore contained 64 reports, while the complete
four-module / 68-report diagnostic correctly remained false because I failed.

J is the exact frozen V5 prefix through `transposeRows_parity`, with its separate
namespace and closing report commands. The packet reconstructs that exact
relationship from the saved cut metadata. J's success supplies evidence for that
prefix. It does **not** establish the later 22 full-module reports or complete
Pattern compilation, and its renamed reports add zero full-module credit.

The earlier full V6 run **47274716696** remains failed. Its 55,623-byte raw receipt,
SHA-256 `bb42e2bf84768b3b2f1f5b239fc73783e58f4ef8f6e8da3b4b397b5a2cb58871`,
records eleven successful modules and 165 allowed reports. The full prior Pattern
source exited `-9` after 890.105 seconds with one recorded OOM-kill increment.
Both genuine receipts and their successful artifact-integrity checks are retained
as bounded text. No artifact ZIP is copied and no diagnostic is rerun.

## Unchanged runtime and limits

The complete V6 driver is preserved except for three metadata substitutions:
the Pattern source hash, packet revision, and matching validation label. The
shell, receipt finalizer, dependency-aware scheduler, compiler commands, cgroup
observations, strict source policy, acceptance predicates, and 191-name audit
source remain exact. Independent modules may still compile after a failure, but
a partial audit never establishes complete acceptance.

Pattern retains its **900-second module cap**. All source compilation shares the
same **1,320-second budget**, with **180 seconds reserved for the audit**. The
container retains **6g memory and two CPUs**. Source options are copied unchanged;
no heartbeat or timeout increase, native evaluation, or unchecked path is added.
Only `propext`, `Classical.choice`, and `Quot.sound` may occur in the required
axiom reports.

The owned workflow remains `.github/workflows/c3333-independent-bridges.yml` on
the same verification branch and concurrency group. Its only change is the packet
prefix to `hosted-lean-bridges-v7`. All **18 exact trigger paths** are retained.
Original worker-source authentication remains Geometry35, Sinz35 and Encoding35.
The current Weighted, prefix-diagnostic and CrossFold work is outside this runtime
inventory.

## Conditional scope

The geometric, finite-budget, catalog, projection and encoding helpers retain all
their explicit hypotheses. Physical budget normalization still assumes admissible
corner counts. Pattern normalization still assumes the saved NW catalog membership
and C3333 corner counts, and chooses an orientation rather than an invariant
packing. The complete saved numeric CNF, all counters and strengthening clauses,
constructive auxiliary extension, refutation bridge, other budget cases, and the
official target remain separate obligations.

The current full Pattern source is **uncompiled as a complete module**. All official,
full-root and publication-intent flags remain false. Even a future successful
191-report helper receipt would retain that conditional scope.

```sh
python3 -B hosted-lean-bridges-v7/review/static_check.py --packet hosted-lean-bridges-v7 --check-manifest
```

The focused preparation checks exact source and statement inventories, the paired
prefix relationship and actual results, retained dependency acceptance, the entire
permitted runtime/workflow delta, and frozen manifests. No Lean execution,
historical controls, source-author checker, network, Git write, launch, or target
state change is performed. Root owns publication and genuine result recovery.
