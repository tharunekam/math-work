# Weighted counter network — hosted repair V2

This new packet keeps **six modules and all 65 required reports**. It changes only
the two uses of the invalid binder `variable` to `idx` in `bitValue`. All eleven
weighted-network theorem statements and proof bodies, literal gates, saved
clauses, imports and axiom reports remain byte-identical. The five dependency
sources remain the exact sources accepted in genuine Signed V2 run 47267141299.

## Actual failure and repair scope

Weighted V1 run 47276293475 at head
`f1880e92b3cf549c1e68fd2dd20cb25f9625646b` failed. Its exact 75,911-byte receipt,
SHA-256 `113815e1f53cf1d13b117bfdf95d81ba2cf6f0eabb4e3a15c474e3900f142258`,
records five successful dependencies and 54 allowed-axiom reports. The weighted
module exited 1 after 19.0169 seconds. Its first parser error rejects `variable`
as a binder at line 19. The ledger contains 101 error messages: three parser
errors, 97 subsequent unknown `bitValue` errors and the maximum-errors message.
The before/after memory counters were unchanged. This was not an OOM result.

The source repair addresses that observed parser failure. Later elaboration and
resource behavior remain unobserved, and the repaired source is **uncompiled**.
The actual false receipt and artifact-integrity record are included; the existing
artifact ZIP is referenced by hash and is not copied.

## Exact request

| Module | Required reports |
|---|---:|
| Geometry35 | 23 |
| Sinz35 | 7 |
| Encoding35 | 7 |
| CounterGates35Review | 6 |
| SignedGateAssembly35Review | 11 |
| WeightedNetwork35Review | 11 |
| **Total** | **65** |

The source still concerns one saved counter: 66 gates and 903 literal clauses
force its 69 positive boundary-bit values to sum to three, conditional on block
satisfaction. Constructive auxiliary extension, physical boundary meanings, the
other twenty networks, the complete strengthened CNF, a kernel refutation and
the official target remain separate obligations.

The workflow remains `.github/workflows/c3333-weighted-network.yml`, named
`C3333 weighted counter network`, with concurrency group
`c3333-weighted-network-53e3f53c6189`. It targets the same verification branch and
the new prefix
`verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189/hosted-lean-weighted-network-v2`.
Its twelve exact trigger paths bind the new request and all six sources.

## Unchanged verification

The entire driver delta is the weighted source hash, revision 1 to 2, and matching
validation label. The workflow changes only the packet prefix. The shell,
finalizer, compiler commands, three-original-source authentication, source policy,
scheduler, cgroup diagnostics and all acceptance predicates remain exact V1.
The weighted cap remains **300 seconds**; the shared source/audit budgets remain
**1,320 + 180 seconds**, with **6g memory** and two CPUs. No source options change.

Acceptance still requires six successful exact modules, full audit scope, all 65
distinct requested reports, verified pins and only `propext`, `Classical.choice`
and `Quot.sound`. Partial audits remain diagnostic. No previous success accepts
the repaired source.

```sh
python3 -B hosted-lean-weighted-network-v2/review/static_check.py --packet hosted-lean-weighted-network-v2 --check-manifest
```

Focused preparation checks bind the two-token diff, unchanged sources and report
inventory, actual failure evidence, exact runtime/workflow delta and manifests.
No Lean, generator, historical controls, solver, network, Git write, launch or
target-state change is performed. Earlier frozen packets remain unchanged;
root owns publication and actual-result recovery after independent closing review.
