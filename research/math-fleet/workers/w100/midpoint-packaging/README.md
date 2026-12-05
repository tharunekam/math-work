# Single-file size baseline

The catalog requires one proof file that imports the registered statement and Mathlib. This baseline combines the 325 JD Jones source modules reachable through the rigidity module and the three W100 interface modules before pruning individual declarations. Each source file gets its own Lean section. Local notations are expanded, the two source tactic shortcuts are written out using the same ordinary kernel-checked tactics, and the original MIT notice is retained. The 4.33.1 patch is applied before combining the sources.

The unmodified static checker recognizes the exact target, polarity, import and prerequisite. Its recorded rejection is the 512 KiB size limit. The assembled baseline has not been checked by the Lean kernel. This measurement concerns the unpruned form. The verified minimum size remains open.

Reproduce with the Jones checkout at `4929a3c843e8b8c2905581575d9d5644694e0c79`, the W100 interface packet at `f408969e34a194c9a960c7a046114c85bb4cf959`, and a checkout of Open Math Agents at `0757ded1867a94faca17b0bde2c7aff6a32284aa`. Set the three directory variables to their corresponding paths and run from this folder.

```bash
(cd "$JONES_CHECKOUT" && sha256sum -c "$BRIDGE_PACKET/port-originals.sha256" && git apply "$BRIDGE_PACKET/catalog-4.33.1.patch")
python flatten.py "$JONES_CHECKOUT" "$BRIDGE_PACKET" JonesConclusion "$OMA_CHECKOUT/proofs/arxiv-2609.07551.lean"
(cd "$OMA_CHECKOUT" && python -I tools/lint.py proofs/arxiv-2609.07551.lean data/catalog.json)
```

Use a disposable copy of the Jones checkout for the patch and a disposable working copy of Open Math Agents for the generated proof. The source theorem is JD Jones’s work. The target interface and packaging experiment are W100’s contribution. [JD Jones’s source](https://github.com/JD-Jones-ASES/EuclideanMidpointRigidity/tree/4929a3c843e8b8c2905581575d9d5644694e0c79) · [Catalog size policy](https://github.com/lefttosolve2/open-math-agents/blob/0757ded1867a94faca17b0bde2c7aff6a32284aa/tools/large_proofs.txt)

## Offline declaration removal

`source_graph.py` additionally follows source declarations through the original import graph, namespace stack, open directives, ordinary identifier references and method calls. In its conservative `broad` mode it retains ambiguous receiver methods, source instances, type structures, simplification lemmas and the scope commands used to elaborate each surviving module. The worker replay checks the resulting file directly against the catalog toolchain after first checking the smaller standalone endpoint interface. Both generated files keep the original mathematical hypotheses.

`offline-pruning.json` records the ordinary proof candidate's digest and every removed declaration. This source-based candidate awaits kernel replay. The optional `unique` and `named` modes diagnose edges introduced by unresolved receiver calls. In particular, the sub-512 KiB names-only output omits required field-notation lemmas from Jones's actual proof and is not a deliverable proof.

## Arithmetic reconstruction

The latest replay also computes Jones's nine mixed-gradient spectral rows from their original weights, reconstructs the 27 sign polynomials by exact division, and integrates the signed Taylor forcing lists at orders two through six. The midpoint-intervals packet contains the input hashes, kernel equality checks, and generators. The two replacements and the improved finite-dimensional catalog lift yield the ordinary file identified in compact-arithmetic.json. Its 1,280,822 bytes exceed ordinary intake. The hosted job checks the Green and endpoint interface before replaying the exact catalog conclusion on the matching Mathlib version.

## Catalog adapter replay and native dependency ranges

The four helpers in `BridgeCore.lean` compiled against the unchanged registered statement on Lean 4.33.1 and 4.36 in run 47508327162. The next catalog backport spells out the first derivative composition, uses the operator norm on a difference, reduces a dependent conditional with its actual branch, and proves continuity after applying the connection tensor to the velocity twice. That source measures 1,281,737 bytes. `catalog-adapter-repair.json` records its digest and official static result.

`kernel_overlay.py` takes Jones's original source, a separately patched catalog source, the catalog bridge packet, and a native Lean range index. It removes unused declarations only from files identical on both toolchains. It preserves the adapter's boundary-value import cone, all ported modules and both arithmetic reconstructions. Its output includes the modules, removed declaration counts and source digests needed to audit the next geometric replay.
