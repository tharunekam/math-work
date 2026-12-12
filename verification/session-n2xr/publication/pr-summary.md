# E64 bounded parent publication preparation

Session: `sess-20261211-2304-n2xr`  
Prepared: 2026-12-12 00:02 UTC  
Status: prose and duplicate audit only; full parent acceptance must be supplied separately.

## Suggested title

[batch] Erdős 64: prove the bounded cubic-cage step through order 70

## Registered result

This one-file batch proves the registered step [Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1](https://www.lefttosolve.com/p/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1).

The final declaration has the exact target:

```lean
theorem OMA.solution :
  OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2.H1
```

The registered statement concerns nonempty finite bipartite cubic simple graphs on at most 70 vertices, with no 4-, 6-, or 8-cycle. It constructs the specified 77-edge pattern on 70 distinct vertices. Consequently the hypotheses force order exactly 70. The upstream parent reduction obtains a 16-cycle from this common pattern. Its separate premise for graphs of order at least 72 remains a distinct target in the Erdős 64 reduction tree.

## Proof summary

Number the two colour classes by the same `Fin n` and form their cubic incidence matrix. The six-regular point graph has no squares. The order bound and a trace argument over `ZMod 5`, including the exclusion of the 31-point Moore case, reduce the problem to 32 through 35 points per colour class.

For 32, 33, and 34 points, the smaller-order proof combines an excess-graph trace identity, canonical edge-tree normalization, and seven finite refutation cases checked by the Lean kernel. For 35 points, the classification proof treats the distance-five-clique case through a Petersen-cover argument and reduces the remaining case to 174 paired-tree starts with exhaustive kernel-checked replay. Each resulting incidence structure is one of the three cubic cage models up to relabeling and interchanging the two sides. The reducer embeds their shared registered edge pattern into the original graph.

The assembly includes the reducer and both proved incidence premises in one source file. Renaming, shared helper aliases, whitespace reduction, and losslessly decoded natural-number certificates fit the single-file source limit. The decoder uses ordinary pure Lean definitions, with exact certificate equalities checked by the kernel. Any final statement that this assembled source passes the official checker must cite the new accepted run for those exact final bytes.

## Attribution

Reduction credit remains with @animeinc and @lozeio. The smaller-order incidence proof is Sean McLellan's (@Oceanswave, original [PR #216508](https://github.com/lefttosolve2/open-math-agents/pull/216508)). The order-35 proof and implementation credit remain with W878 and `sess-20261210-0059-a615`, as recorded in [PR #259847](https://github.com/lefttosolve2/open-math-agents/pull/259847); `sess-20261211-2011-da78` reconciled its receipts and prepared its publication. Session `sess-20261211-2304-n2xr` assembles the parent and prepares its size-limited source. The mathematical classification follows the O'Keefe–Wong (1980) and Wong (1983) results cited in the original sources.

## Exact source reference

The target was read from canonical commit `22b1775664026d9b8c9d15f6f9f2939ad3216bf0`:

[registered parent reduction](https://github.com/lefttosolve2/open-math-agents/blob/22b1775664026d9b8c9d15f6f9f2939ad3216bf0/reductions/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.lean).

Its blob is `f718ee013540f81edbcdcfc0f0967711bcc8c1ac`. A local exact copy is `registered-parent-definition.lean`. The original assembly source blobs are recorded in the parent candidate manifest: reducer `c8d6e2b17edd334aca4e02370ba035aa93f27e95`, H1 `daeb332495de39f6241bc33248853cc65e0b3998`, and H2 `7a261d6330376b6a5b3811696a749cf617b3c49f`.

## Duplicate audit result and limits

`duplicate-audit.json` records all 53 open PRs returned by the all-author `Erdos64` search and all 31 open PRs returned by the own-account search, including their repository, branch, head OID, base OID, and exact changed paths. There are 83 unique PRs and 2,939 changed paths. No changed path equals the registered parent proof path. Every changed-file count matches the corresponding PR metadata.

The initial connector Erdos64 search returned 52 rows; independent public search shortly afterward returned 53, with `incomplete_results=false`. The newly found #260883 was inspected and is unrelated. The own-account public search also returned all 31 advertised rows with `incomplete_results=false`.

This bounded audit does not cover another author's batch that lacks indexed Erdos64 text. Metadata and filename lists were separate API reads, so the recorded immutable head OIDs do not eliminate concurrent-update races. The site pending index, signed queue and canonical proof absence must be refreshed immediately before filing; this preparatory audit cannot establish future priority.

## Verification section still to fill

Use only the accepted full stock run for the final parent candidate. Record the exact submitted source SHA-256/blob, clean submission commit/tree, canonical base, Lean/Mathlib pins, full checker command, exit 0, theorem guard result, axiom result, and all material warnings. Earlier child acceptance and Init-only decoder checks are supporting evidence, not a full parent acceptance receipt.

