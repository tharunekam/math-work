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
