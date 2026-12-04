# Weighted V2: three exact source prefixes for diagnosis

These sources isolate bounded compilation regions of the **unchanged weighted
V2 source** after its actual hosted memory failure. They are uncompiled
diagnostic copies. They do not replace any of the original full module's eleven
required theorem reports or the original six-module / 65-report acceptance set.

## Actual failure being investigated

Run **47278861761**, commit
`59aef16cf812f8cc2c9683643b30ae83f4a2c7fe`, checked weighted source SHA-256
`cf4a0b0131c9ea901aa1dcdf904474d6ace0f697153ce33a966435bf0c1e7730`.
Its five dependencies passed 54 reports. The weighted process exited with
`-9` after about 214.572 seconds under its 300-second cap, with `stopped_for`
null, no compiler error entries, and empty stdout/stderr hashes. Its cgroup
`max`, `oom`, and `oom_kill` counters rose from zero to 7572, 34, and one.
This establishes a memory kill; it does not identify which declaration was
being processed.

The exact raw receipt is 23,772 bytes, SHA-256
`d2fa6a3c7d1eac358769735961eafaa38e14350ce306a7ec28f9d460d09f32aa`.
The independent artifact-integrity report is 11,180 bytes, SHA-256
`512a735f664a3783ac4f84c0be8c7a29a5fb8c11f3ffb955fe578669b836c298`.
Its integrity checks passed and its helper result remains false. The original
receipts and ZIP stay in their existing locations; this packet copies none of
them.

## Three cuts

| Module | Last included theorem | Included reports | Closed namespace |
|---|---|---:|---|
| `WeightedNetwork35ReviewPrefixA` | `cross_level_0_conservation` | 1 | `Packing35.WeightedPrefixAReview` |
| `WeightedNetwork35ReviewPrefixB` | `cross_gates_conservation` | 7 | `Packing35.WeightedPrefixBReview` |
| `WeightedNetwork35ReviewPrefixC` | `cross_formula_eq` | 8 | `Packing35.WeightedPrefixCReview` |

A includes the gate/input definitions and the first level's 34-gate conservation
proof. B adds the remaining five level proofs and the weighted telescope. C
adds the exact unit and 903-clause definitions and the closed kernel equality
that binds them to the assembled gate formulas.

Every source retains its exact original byte prefix except **one opening
namespace substitution**. It then appends only the corresponding `#print axioms`
commands and its matching namespace close. There are no self-qualified local
references to rewrite. The predicate definitions, signed literal occurrences,
gate order, clause rows, theorem statements and proof bodies are byte-identical
to their portions of the original source.

Distinct namespaces allow all three diagnostic modules to be imported and
audited together without colliding constants. The 16 prefix report names are
pairwise distinct and separate from the 54 accepted signed dependency reports.
The original weighted namespace and its eleven report names remain untouched.

## Interpretation of later results

A successful cut certifies the declarations actually included in that copy.
Comparing successful and unsuccessful cuts can narrow the next investigation
to a smaller source interval. A failed cut, including a timeout or memory kill,
does not by itself identify an individual theorem or establish a logical error.
No outcome from these copies accepts the complete original weighted module.

This preparation requests the existing **180-second per-prefix cap**, with the
same **1,320-second compilation + 180-second audit budgets** and **6g** memory
limit. The prospective diagnostic request is **eight modules / 70 reports**:
the genuine signed five-module / 54-report dependency set plus A/B/C's 1/7/8
reports. It retains all full weighted acceptance requirements independently.
No heartbeat, local proof body, runtime driver, or resource control is changed
by this source packet.

## Reproducible check

`prepare_prefixes.py` reconstructs all three expected sources in memory from
the pinned complete V2 source. Its command-line entry point is check-only:

```text
python -B prepare_prefixes.py
```

The check verifies exact cut byte offsets, original and renamed prefix hashes,
the sole namespace substitution, the appended report/close suffixes, full
theorem inventories, distinct audit names, exact failure receipt and artifact
integrity, unchanged accepted dependencies, all requested bounds, and every
source/status/provenance flag. A guard rejects file writes, subprocesses and
network access. Once sealed, it also verifies the complete packet manifest.

An independent source construction review passed without source changes:
`WEIGHTED-PREFIX-PREPARATION-V1-SOURCE-REVIEW.json`, 4,529 bytes, SHA-256
`38b74574637c239b11fe2643380ebfb6a8efff866bd60ca54d5c2a60f24292fe`.
It checked the exact cuts, namespace substitutions and closes, unchanged
bodies/data/options, source inventories and all 70 distinct audit names. It did
not run Lean or locate the memory failure. The construction provenance snapshot
read by that review is preserved exactly in
`reference/PRE_REVIEW_PROVENANCE.json`; the final provenance adds the review
binding while preserving every prefix construction row.

`PROVENANCE.json` contains every source hash, byte count, cut offset, original
prefix hash, renamed prefix hash and suffix hash. `STATIC_REVIEW.json` records
only these preparation checks. No Lean compilation, new theorem acceptance,
official checker, target lease or publication action is claimed.
