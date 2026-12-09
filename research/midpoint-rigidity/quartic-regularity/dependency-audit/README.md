# Dependency audit of the accepted standalone midpoint proof

JD Jones's pinned proof imports 325 of its own modules in the transitive closure of the rigidity theorem. The registered statement adds three adapter modules. The previously archived Lean 4.36.0 kernel graph for the exact registered statement visits all 328 modules, including dependencies introduced by typeclass resolution and simplification. Every top-level section in the accepted Lean 4.33.1 file contains a declaration whose name and home module match that graph. The source has 1,312,985 UTF-8 bytes and the ordinary limit is 524,288.

Of the 2,081 named declarations in the accepted file, 2,049 match reachable native declarations. Some of the other 32 implement changes needed for the Lean 4.33.1 port. Their combined source spans cover 19,787 bytes.

The witness table follows 877 edges from the closing theorem to 878 named declarations. Each edge occurs in the original kernel graph and the later file explicitly spells the cited identifier in the citing declaration. The cited final name component is at least eight characters long and unique among the 2,081 declarations. The check excludes lines with common optional tactic branches and rejects potential local bindings that could shadow the identifier. These 878 disjoint source spans contain 641,672 bytes, excluding imports and license text. Keeping the spans and their proof bodies already exceeds the ordinary limit by 117,384 bytes.

This analysis identifies no complete mathematical section that can safely be discarded. A substantially different proof could replace the source bodies used by this witness. The historical kernel graph and the current source match measure a particular proof organization. A dependency trace from the accepted F10 binary and a fresh kernel run would be stronger evidence for deleting individual commands.

The source and graph are both available at immutable commit `96b73a11ede13ad76e6333b970e9c99c7dff212e` in `tharunekam/math-work`.

- The accepted source is `research/math-fleet/workers/w100/midpoint-packaging/compact-f7/full-root-f10/arxiv-2609.07551.lean`.
- The registered-statement kernel trace is `research/math-fleet/workers/w100/midpoint-kernel/native-exact-reachable.jsonl.gz`. The [source run](https://github.com/tharunekam/math-work/actions/runs/47515006709) used Lean 4.36.0. The [F10 acceptance](https://github.com/tharunekam/math-work/actions/runs/47551785522) used Lean 4.33.1.

Run `python verify_witnesses.py F10.lean native-exact-reachable.jsonl.gz strict-witnesses.jsonl.gz` to recheck the witness edges, source spans, versions by input digest, and byte count.
