# E107 full 990-case packet: owned source freeze

Session `sess-20261211-2304-n2xr` owns
`e107_canonical_full_990_packet_verification_n2xr`, atomically claimed on the
shared branch at `93ec6202760120152118e42d61bd52c548853ea4`.
This checkpoint freezes source and static evidence only. The full packet
has no new stock or native acceptance at this point.

## Exact source preservation

There are 52 owned source files under
`lemmas/E107CanonicalPacketN2xr/candidate/`: 16 reductions including the root,
and 36 proof leaves. Total source size is 17,205,192 bytes; the largest
individual file remains 493,034 bytes, below the unchanged 524,288-byte cap.

The original packet is preserved at commit
`073080b22642be453ad734179eb6e23808ef9dd6`, under
`lemmas/E107CanonicalL8f5/full-candidate/`. Its tree is
`a07d1dc31e219e434a66eeb5917f0843f28eda4d`.
The exact original manifest is copied as
`original-full-packet-manifest.json`, 941,515 bytes, SHA256
`e918804698ee0f23113afeccbf1171647097d1393b00fa038b36c234ba504a17`,
Git blob `c11183a929c804c5af080213dd3c1a8419eb5777`.
It preserves every original source and all 990 per-case provenance records.

All 51 descendants are byte-identical to their original sources. The sole
source change is the same reviewed ten-byte insertion already being checked
in the separate prototype run. At original root line 2817:

```lean
-- Original
(simp_all [Row.lits, Satisfied, Atom.value]; grind)
-- Owned copy
(simp_all [Row.lits, Satisfied, Atom.value]; all_goals grind)
```

The resulting root is exactly the current prototype `Root.lean):
330,552 bytes, SHA256
`b3f11c1beb3f2f7b0fd15175474352308709280d3eb08fa1e9f16cbda751ec4b`,
Git blob `66aa13f11663587681fd3c25617f647523512aea`.
Reversing that insertion reproduces all original 330,542 bytes.
`original-root.lean` and `source.patch` preserve the exact comparison.

Namespaces, imports, theorem signatures, public hypotheses, data literals,
options and every original source credit remain unchanged. In particular,
W9061580, W9061629, b95b, 92ea, A639, 3823, 7759, l8f5 and all other named
contributors retain the credits written in the sources.

## Complete dependency coverage

The authenticated source graph has four levels: one root, four quadrant
reducers, eleven intermediate reducers, and 36 proof leaves. Every one of
the 51 child obligations has exactly one provider with the same interval.

| Root hypothesis | Exact case interval | Descendant reducers | Proof leaves |
|---|---|---:|---:|
| H1 | [0,256) | 3 | 6 |
| H2 | [256,512) | 5 | 13 |
| H3 | [512,768) | 4 | 11 |
| H4 | [768,990) | 3 | 6 |

The actual source data covers indices 0 through 989 exactly once. It contains
1,648 predicted chunks, 2,603 `trace_extend` applications, 990
`trace_finalize` applications and 64,335 trace words. Each extension still
requires its genuine Lean `decide +kernel` equality; each finalization
requires the exact empty-clause equality.

The public root equivalence exposes the original finite unsatisfiability
predicate using standard Nat/Bool/List/Array data. The four top reducers
use it backward. The eleven intermediate reducers use byte-identical
private `RawRefuted` definitions. Leaves use the equivalence forward after
the canonical trace soundness theorem. The root's four hypotheses and
registered H2 conclusion are unchanged.

The sample-21 prototype is separate: it uses the alternate H1.R1 path,
while this packet uses H1.R2. Its one case is included again in the full
[0,101) leaf. The original table and four trace words for case 21 match
exactly. A successful prototype does not establish these 36 full leaves.

## Verification and provenance

`source-manifest.json` contains all owned/original file hashes, exact target
and source paths, direct imports, modules, hypothesis counts, theorem names
and intervals. It keeps full-packet acceptance and root-problem flags false.

`audit_source_and_dependencies.py` is a read-only Python audit. It rehashes
every file, verifies every unchanged descendant against the immutable
original manifest, checks the sole root delta and audits actual declaration,
import, provider, interval and trace-chain shapes. Its successful output is
`source-audit.json`; stderr is empty. No Lean, generator, native compiler,
kernel checker or hosted job is executed by this audit.

Run it from an ordinary checkout containing this checkpoint:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 verification/e107-reduced-9538/session-n2xr/canonical-packet/source-freeze/audit_source_and_dependencies.py
```

The source audit's adaptation from the preceding read-only original-packet
auditor is retained in `auditor-adaptation.patch`. The exact earlier audit,
its output, its one corrected Python tuple/list comparison, source readbacks,
bounded ownership observations and findings are retained under
`read-only-audit/`. Those observations preceded the full-packet claim and
are preserved as historical evidence rather than rewritten.

The bounded ownership audit finished at 04:01:31 UTC on December 12, 2026.
It inspected all 15 then-current swarm branches plus main, including both
heads that moved during the audit. It found no commit labelled with
`sess-20261211-2248-l8f5` since 03:20 UTC; the last such E107 commit was
02:32:44 UTC. It does not assert global inactivity on unknown isolated refs.
The later exact full-packet claim is independently retained in
`claim-readback.json`.

## Remaining gate

The separate prototype run is `48927655229`; its sole monitor and source
remain untouched. The root session prepares the full-tree checker. Before
any launch, the current prototype disposition and independent full source,
gate, runtime, resource and artifact review are required.

`ADAPTATION_PLAN.md` records the concrete ancestor-closure and separate
leaf-audit requirements. It is a design review, not an active workflow.
A full accepted result requires exact unchanged-stock, strict compiler,
independent kernel, type and standard-axiom evidence for every required
file. Fresh actual-fork replay and ordered upstream registration remain
separate publication gates.

This checkpoint changes no peer source, active workflow, prototype gate,
shared ownership file or upstream repository. It claims no completed 990-case
canonical theorem, registered H2 acceptance, upstream PR, merge, or entire
Erdős 107 solution.
