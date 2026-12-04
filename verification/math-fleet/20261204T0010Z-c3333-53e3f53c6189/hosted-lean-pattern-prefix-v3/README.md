# Pattern prefix diagnostics V3 — exact F/G/H boundaries

This is a **diagnostic-only request for five modules and 98 reports**. It checks
three exact prefixes of the full V4 Pattern source under independent namespaces.
It does not accept the full 26-report Pattern module or the 191-report bridge
request. Those requirements remain intact and unaccepted.

| Module | Reports | Exact ending boundary |
|---|---:|---|
| Geometry35 | 23 | Unchanged accepted dependency |
| PhysicalSymmetry35Review | 37 | Unchanged accepted dependency |
| PatternPrefixFReview | 8 | `transposeIndex_no_fixed` |
| PatternPrefixGReview | 13 | `pattern_bounds` |
| PatternPrefixHReview | 17 | `representativeFlags_eq` |
| **Total** | **98** | **60 dependency reports + 38 diagnostic names** |

F covers the parity representation and symbolic transpose-index facts. G also
covers representatives, normalization, pattern cardinality and coordinate
bounds. H adds inside-board membership, pattern transpose/no-fixed facts and the
saved representative-flag equality. The three prefixes each import only
PhysicalSymmetry35Review; no prefix depends on another prefix.

## Actual evidence motivating these boundaries

Full bridge V6 run 47274716696 at head
`d560b54641fa42cf24e2a841edbb47b043f151b4` failed. The 55,623-byte raw receipt,
SHA-256 `bb42e2bf84768b3b2f1f5b239fc73783e58f4ef8f6e8da3b4b397b5a2cb58871`,
records eleven successful modules and 165 allowed-axiom reports. The full Pattern
process exited `-9` after 890.105 seconds with no compiler errors. Its observed
memory events changed from zero to `max=44`, `oom=1`, `oom_kill=1`. The artifact
integrity report binds the exact failed source, empty logs and retained outputs.
No failing internal theorem is inferred from the elapsed time or buffered logs.

Earlier prefix V2 run 47272520641 accepted C's four reports, while D and E each
exited `-9` with an additional OOM-kill event. Its false receipt retained 64 partial
reports. The full V4 source subsequently changed the parity proof route, so these
new prefixes use **exact full V4 bytes**, not the older C/D/E bodies.

The included raw receipts remain false. The existing artifact ZIPs are referenced
by exact hash and are not copied into this text-only packet.

## Exact construction and scope

The full source is 36,435 bytes, SHA-256
`3a42f9fb0eb56740c040531538f17fe64cdfef6a339bcf6364a3d92ced77be45`.
F, G and H cut it at byte offsets 22,152, 27,035 and 30,207 respectively, through
the original markers at lines 827, 932 and 986. Each source prepends an ordinary
diagnostic comment, renames one namespace opening, and appends its exact axiom
reports and matching namespace close. All retained definitions, data, options
and proof bodies remain byte-identical.

The prefixes have 8, 13 and 17 axiom reports. Their `#check` marker counts are 8,
13 and 16 because the retained `pattern_inside` theorem has no original marker.
The 38 names under distinct namespaces are diagnostic bookkeeping and do not
provide additional full Pattern theorem credit. The sources are **uncompiled**.

## Unchanged bounded verification

The runtime derives from frozen prefix V2. Its delta is limited to exact inventory,
revision/counts, matching validation labels and descriptive diagnostic scope.
Original worker-source authentication is **Geometry35 only**. The shell,
finalizer, process commands, pins, source policy, scheduler and cgroup observations
are unchanged.

Each prefix remains capped at **180 seconds**, with the same **1,320-second source
budget plus 180-second audit reserve**, **6g memory** and two CPUs. The scheduler
continues independent prefixes after a failure, but acceptance requires all five
exact modules and all 98 distinct allowed-axiom reports in full audit scope.
Partial reports never constitute complete diagnostic acceptance.

The existing diagnostic workflow `.github/workflows/c3333-pattern-prefix.yml`
keeps its name `C3333 Pattern prefix diagnostics` and concurrency group
`c3333-pattern-prefix-53e3f53c6189`. Its eleven exact trigger paths now point to
`verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-pattern-prefix-v3`
on the same verification branch.

```sh
python3 -B hosted-lean-pattern-prefix-v3/review/static_check.py --packet hosted-lean-pattern-prefix-v3 --check-manifest
```

Focused preparation checks cover exact byte reconstruction, namespaces and
report inventory, genuine failure/dependency evidence, whole runtime/workflow
delta and frozen manifests. No Lean, solver, generator, historical controls,
network, Git write, launch or target-state change occurs. Root owns publication
and actual-result recovery after independent closing review.
