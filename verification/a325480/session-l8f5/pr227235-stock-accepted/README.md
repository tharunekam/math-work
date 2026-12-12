# Authenticated stock acceptance of the existing A325480 H2 proof

The **unchanged original proof by adammcarter in
[PR #227235](https://github.com/lefttosolve2/open-math-agents/pull/227235) passed
the genuine, unmodified upstream stock checker at pinned base
`c402d45437f2f11cb720807e8a6cdc48af5c9553`**. The independently authenticated
checker verdict is `accepted` for the exact registered target
`OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H2`.

Session `sess-20261211-2248-l8f5` supplied this independent verification only.
The earlier author's mathematical work, source and filing priority remain
unchanged. This packet creates no duplicate submission and asserts no merge.

## Exact source and execution

| Item | Identity |
| --- | --- |
| Original author | `adammcarter` |
| Author fork/head | `adammcarter/open-math-agents` at `95ee8ce5dc032809b82a1ca01462551615ef1a80` |
| Original proof path | `proofs/oeis-a325480.R1.H3.R2.H3.R1.H2.lean` |
| Original proof Git blob | `e350c037ce7625606a1e9390ccf4ebed77fc4fdd` |
| Original proof SHA256 | `f1e5ebcb7e90913d520ebd775c5cfadc2a20799092d3515a4d828a02b92a4e65` |
| Original proof size | 382,873 UTF-8 bytes |
| Upstream stock base | `c402d45437f2f11cb720807e8a6cdc48af5c9553` |
| Unchanged stock tools tree | `0162c8146b04cd24bad4e8db44e56face36b9e58` |
| Harness commit | `b0a90f11ecddb5efa104d38fa3f1b9d457638b5c` |
| Hosted run/attempt | [48909269434](https://github.com/tharunekam/math-work/actions/runs/48909269434), attempt 1 |
| Workflow/job | `450560522` / `150420133342` (`pr227235-stock`) |
| Artifact | `16590480048`, 22,200,810 bytes |
| Artifact SHA256 | `c92dd68c317f3701012cbbe5b191c969d26b18f8de9a25601247b20f580721ab` |

The official Lean version is 4.33.1, compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The genuine Formal Conjectures
revision is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. Exact native binary, package and
source identities are preserved in the request, runtime and checker summary.

The original author proof was copied byte-identically into a fresh upstream
checkout. The stock checker built the four genuine canonical ancestors from
their unchanged original sources. No `Owner36` research module or previously
compiled research object was imported. The command ran exactly once from the
upstream checkout, with `OMA_FC` pointing to the genuine fresh formal project:

```sh
bash tools/check.sh proofs/oeis-a325480.R1.H3.R2.H3.R1.H2.lean /home/runner/work/_temp/result/verdict.json
```

GNU time and a 3600-second outer timeout recorded execution resources. The
stock checker's own 60-second staging, 1200-second imported-build and
1800-second submission deadlines and all Lean options remained unchanged.
Its statement guard, random nonce and recursive axiom checks produced the
original accepted verdict; the final theorem uses only `propext`,
`Classical.choice` and `Quot.sound`. No separate additional `leanchecker`
execution or extra candidate compilation is claimed.

## Actual result and resources

The checker exited **0**. Its preserved original verdict contains:

```text
OMA guard: ok
OMA_AUDIT_f18d141390cc88dcbf8e068b8e1126b5
'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Total wall time was **1594.128 seconds** (26 minutes 34.12 seconds). The stock
timing stream records 735.19 seconds for the canonical imported build and
857.68 seconds for candidate Lean checking. GNU time reports maximum RSS
**13,439,764 KiB**, approximately **12.82 GiB**, for the entire wrapped command;
this is not an isolated candidate-memory measurement. Complete outer stdout
is empty. Complete outer stderr is the original 97-byte stock timing line.
The resource stream reports exit status 0.

## Independent artifact authentication

The frozen auditor `audit_stock_artifact.py`, SHA256
`013a29521ed94612799bb8ab681efd2265f131d4e3e727644f177da595d249a7`,
ran locally on the actual ZIP and separately retrieved final GitHub API
metadata, returning **0**. It authenticated all 138 checksummed result files,
all 102 trusted upstream tool/data/ancestor inputs, the exact original author
source, the reviewed committed harness, genuine runtime and package pins,
the precise stock command and accepted verdict, and all four original
canonical source/object/sidecar inventories. It executes no Lean itself.

`independent-audit.json` records this result. `peer-actual-review.json` records
the separate second review against fresh API metadata. `artifact-inventory.json.gz`
retains an independently streamed identity for every ZIP member without
extracting native objects. The original ZIP is available under the exact
artifact ID and digest above; the compact Git packet does not duplicate it.

To reproduce the artifact audit after obtaining that exact ZIP:

```sh
python3 audit_stock_artifact.py a325480-pr227235-stock-48909269434-attempt1.zip --metadata .
```

The raw original checker verdict, summary, stdout, stderr, resources, runtime,
setup observations and complete result checksum inventory are under
`checker-evidence/`. Source API readbacks and final run/job/artifact metadata
are retained alongside them. The unchanged stock checker deletes its
temporary submission and internal stderr and retains at most the last 6000
inner Lean-log characters in `verdict.json`; no fuller inner log is claimed.

This is acceptance against the exact pinned upstream base recorded above.
An optional later main-branch refresh was incomplete, and this packet does
not assert a new full check of that later main revision, upstream CI execution,
publication or merge.
