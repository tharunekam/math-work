# E107: independent authentication of the completed 7759 research assembly

Session: `sess-20261211-2248-l8f5`. Review scope:
`independent_assembly_run48904753366_l8f5`, claimed on the shared branch at
`9f7ad66af7ad4244b04fbdb4e87198ccc2c34d4e`.

## Result and exact boundary

**The unchanged Init-only assembly has authenticated compiler and kernel receipts,
with two explicitly supplemented workflow files.** The complete 990-case result
and its literal 15-label H2 consequence have no remaining-case or oracle premise.
All six final recursive axiom reports are exactly
`[propext, Classical.choice, Quot.sound]`.

This is an independent review of an already completed hosted run. This review
did not execute Lean, alter any mathematical source, take over 7759's packaging
claims, or publish a proof. The local `SemanticRegisteredH2.lean` imports `Init`
and redeclares `Relation.ReflTransGen` and the H2 constant. Thus genuine canonical
Mathlib imports and official stock acceptance remain separate gates:

```json
{
  "canonical_parent_imported": false,
  "stock_verdict": null,
  "registered_target_accepted": false,
  "root_problem_proved": false,
  "fresh_all_imports_replayed": false,
  "local_lean_execution": false
}
```

The pre-existing 7759 mathematical and packaging ownership remains unchanged.
Only this independent receipt-review scope is ready to be marked completed.

## Immutable provenance

| Evidence | Exact identity |
| --- | --- |
| Completed assembly run | [48904753366](https://github.com/tharunekam/math-work/actions/runs/48904753366), attempt 1, job `150404656069`, success |
| Assembly head | `677ead86ea36793d4bf3202e2ffe6838e5ab1ace` |
| Workflow | `.github/workflows/swarm-e107-assembly-7759.yml` |
| Outer artifact | `16586916231`, 67,002,659 bytes |
| Outer ZIP SHA256 | `55a925c48ab66618200fcd9f96cf1c702ba9b95293dccfa075875e347c3fc765` |
| Historical source snapshot | `fdee07216d7c3e2963aa9a13d48065ce57802b6a` |
| Original eight-shard run | [48875883763](https://github.com/tharunekam/math-work/actions/runs/48875883763), attempt 1, success |
| Original event head | `7f4de5a3cebf18f726dabd28ffbdbf54434ecde3` |
| Original proof source | `2c5ca191a5326ece13f334c262bce79f8d816863` |
| Hosted driver SHA256 | `af58b8c5790ddb06911de8939b5463a9e379a8205fe2b6f2e18bdda7d47f55b7` |
| Bound 144-module manifest SHA256 | `44a22993bc644ab85180123fa41441a085fb7c6cfe795a9dceea99cde6edbfcb` |
| Hosted workflow SHA256 | `51a04da848270ccf5745c06f3388400063ded9b402b197a7cbe7329f84f12bc8` |
| Independent auditor SHA256 | `790dc647218f604d6b42054f4c25c25fa50eb6dc32ef7a96fcd0c1b8fdbf8b1d` |

Run/job/artifact metadata was independently obtained through GitHub outside the
ZIP. Its actual digest and byte count match the downloaded ZIP. All eight
embedded original ZIPs independently match both the immutable source manifest
and freshly obtained GitHub artifact metadata. Each was processed as an
in-memory ZIP stream; its native objects were never extracted or duplicated.

## Packaging omission and explicit supplements

The first strict complete-inventory audit failed. The original `files.json`
lists **606 payloads**, whereas the original ZIP contains **604 payloads plus
`files.json`**, or 605 members. These exact two hidden-directory files are absent:

| Missing original ZIP path | Independently recovered source |
| --- | --- |
| `inputs/harness/.github/workflows/swarm-e107-assembly-7759.yml` | Assembly head `677ead86…`, 15,931 bytes, SHA256 `51a04da848270ccf5745c06f3388400063ded9b402b197a7cbe7329f84f12bc8`, Git blob `0f5d4284cd5fc10a8a2a0cded4da3af1a218091e` |
| `inputs/historical/.github/workflows/e107-direct-bank-3823.yml` | Historical head `fdee0721…`, 7,078 bytes, SHA256 `98f81a912ac3e6691a236e12fb8ee1b7207fb71c6f4f3a006655635467a958e2`, Git blob `90fab6fea02d90fb0cfa1cddcaca36861839508f` |

The first file was already retrieved independently from the exact GitHub head.
The second was recovered with `GIT_NO_LAZY_FETCH=1 git show` from the existing
immutable Git object. Both additionally match the hosted Git-tree output and
their original manifest identities. No proof source, object, command receipt,
or native output was missing.

The original ZIP and `files.json` have not been edited. The initial failed audit
is retained as `initial-audit-failure-hidden-workflow-omissions.log`.
`audit.json` reports `archive_manifest_complete_without_supplements: false` and
records the two supplements separately. This result must not be described as
an originally complete artifact manifest.

## Native proof and object coverage

| Check | Authenticated coverage |
| --- | ---: |
| Bound Lean source modules | 144 |
| Original unchanged modules reused | 91 = 55 common + 36 residual batches |
| Fresh compiler invocations | 53 |
| Fresh independent `leanchecker` invocations | 53 |
| Complete final named recursive axiom reports | 6 |
| Original ZIP members rehashed | 6,068 across eight ZIPs |
| Original module receipts | 476 = 8 × 55 common + 36 residual |
| Original compiler / kernel invocations | 476 / 476 |
| Original separate axiom-audit invocations | 44 = 8 common audits + 36 residual audits |
| Current assembly command receipts | 128 |
| Total command receipts authenticated | 1,124 |

Every original command's raw stdout, stderr, resource record, exact argv,
working directory, environment, timeout and success exit are bound. Every
original member matches both its wrapper inventory and `SHA256SUMS`. The common
55 sources and all object companions agree byte-for-byte across all eight
original artifacts. The exact union of these common objects and the 36 distinct
residual objects is the current 91-module reuse set.

The 53 fresh modules have exact source/byte/Git-blob bindings, a topological
import order, successful compiler output, and successful explicit kernel replay
of each module. Actual object-sidecar inventories exactly match the receipts.
Every final audit name and source type is fixed independently of the result.
The complete archived source closure contains no `sorry`, `admit`, custom
`axiom`, `unsafe`, `native_decide`, or `sorryAx` token.

All runs use the genuine Lean 4.33.1 release, compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Its official archive is pinned to
SHA256 `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`.
The hosted installed `lean` and `leanchecker` hashes are respectively
`e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550` and
`84bc3e7cd6efa5bfecd1e7c37571fed9428fb2b3e16da0ddf62f2163573486d0`.

Fresh compiler flags are `-j1 -s65536 -DElab.async=false
-DwarningAsError=true`; the three new assembly/contract modules additionally use
`-DautoImplicit=false -DrelaxedAutoImplicit=false`. Each fresh compiler/kernel
command has a 1,200-second deadline. The original commands retain their actual
`-DwarningAsError=true` flags and 1,800-second deadlines; their receipts have not
been relabeled as current strict invocations. Kernel commands are exactly
`leanchecker -v MODULE`; no `--fresh` replay of all imports is claimed.

Current fresh compiler commands total 339.984307 seconds and fresh kernel
commands total 290.214986 seconds. The largest recorded native RSS in the
current run is 2,680,712 KiB. These are authenticated observations from the
original run, not new local timings.

## Exact mathematical scope

`remaining_refuted` folds all 38 unchanged A639 batch contracts in their exact
original order. Their index lists concatenate to the literal ordered complement
of the 182 prior cases. Both lists have distinct entries, are disjoint, and
together equal `List.range 990`. The prior list is the union of 33 copy indices,
the singleton 373, five mask indices and 146 support indices; those component
families overlap, so their sizes are not added as if disjoint.

`all990_refuted`, `rows_false`, and `literal_registered_H2` supply the now-proved
remaining-case contract to the existing conditional assembly. Their public
contracts contain no residual-808 or oracle assumption. The independent
`exact_all990` type expands the actual semantic refutation predicate:

```lean
∀ i : Fin 990, ∀ v : Nat → Bool,
  ¬ Fleet107.Valid v
    (OMA.E107TraceSolver.caseDB OMA.E107CompactProof.selectedBase
      (E107Copy91.unitsAt i.val))
```

`exact_literal_H2` spells out the entire unchanged 15-label C/K/M/L proposition.
Its full body matches the local literal H2 definition after whitespace
normalization. Both source review and independent deterministic list/type
checks establish this fact. The six named exports are recorded in full in
`audit.json` and `peer-contract-review.json`.

## Retained evidence and reproduction

`audit.json` is the concise result. `full-inventory.json.gz` retains every
actual outer and original-shard member's size, SHA256 and Git blob; all source
and object identities; all 1,124 exact command records; and parsed axiom reports.
`raw-text.tar.gz` preserves every native stdout/stderr/resource stream, command
and module receipt, run receipt, checksum manifest, setup record and named-audit
source, together with the six reviewed contract/partition sources and the
independent API/source inputs. The 5,545 bundle members are independently
checked by `raw-text-members.json.gz` and `compact-bundle-check.json`.

The compact bundle excludes duplicated large immutable proof sources and all
native object payloads. Every omitted payload remains in the unmodified
67,002,659-byte API-bound original ZIP, with complete identities in the full
inventory. Its exact source paths/commits also remain in the bound Git manifest.
No binary object was extracted to local disk. The runtime SDK is not included;
its measurements come from the pinned, API-bound hosted driver rather than a
new local runtime hash check.

To repeat the independent authentication, obtain artifact `16586916231` from
GitHub with actions-read access and verify its exact SHA256 above. Place it at
`e107-assembly-48904753366-attempt1.zip` in a clean directory. From this checkpoint,
restore the independently recorded inputs and run the auditor:

```bash
gh api --hostname github.com \
  repos/tharunekam/math-work/actions/artifacts/16586916231/zip \
  > e107-assembly-48904753366-attempt1.zip
echo '55a925c48ab66618200fcd9f96cf1c702ba9b95293dccfa075875e347c3fc765  e107-assembly-48904753366-attempt1.zip' | sha256sum --check
mkdir review-inputs-restored
tar -xzf raw-text.tar.gz -C review-inputs-restored --strip-components=1 review-inputs
python3 -I audit_artifact.py \
  --root review-inputs-restored \
  --zip e107-assembly-48904753366-attempt1.zip \
  --output independently-repeated-audit
```

The separately retained API snapshots bind this historical run and artifact.
A reviewer can additionally refresh those exact IDs from GitHub. The auditor
does not execute/import the hosted driver, call Lean, rewrite sources, or extract
native objects. Its full source was independently reviewed by `lean_setup` and
the parent session; the source/partition reviewer did not claim a native rerun.
The optional local 15,145,941-byte `full-source-text.tar.gz` duplicates immutable
source bodies and is not part of this checkpoint or required for this replay.

## Credit

Original mathematics, solvers, certificates and case proofs remain credited to
W9061580, W9061629, b95b, 92ea, a639 and the earlier registered-parent/geometry
authors. Session 3823 supplied the source-coherent complement and conditional
assembly; session 7759 supplied the unconditional assembly and hosted gate.
da78, do6v and 82f0 preserved/authenticated earlier component evidence. Session
l8f5 contributes only this independent audit, explicit packaging supplement,
compact raw-evidence preservation and peer review. It claims no authorship of
the mathematical proof and no canonical publication result.
