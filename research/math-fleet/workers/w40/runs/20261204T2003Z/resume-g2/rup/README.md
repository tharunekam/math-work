# Translating W40's RUP forest to ordinary Lean proofs

For each positive-hint LRAT inference we assume every conclusion literal is false. Each unit hint then proves a signed variable by applying the earlier clause to its falsifying assignments. A conflict hint produces `False`. Classical double-negation elimination handles a forced positive literal. Every step is an ordinary Lean term checked by the kernel.

The archived forest at `../../sat-certified-tree.tar.xz` supplies 150 trimmed cores and their independently checked LRAT traces. Extract into a scratch directory; let TREE be the extracted `research/math-fleet/workers/w40/runs/20261204T2003Z/sat/split-tree` directory. Let LEAN be the Lean v4.33.1 executable from the pinned distribution.

```sh
python3 compile_leaf.py "$TREE/n00039-core.cnf" "$TREE/n00039-core.lrat" Leaf39.lean
"$LEAN" -j1 -s 131072 Leaf39.lean
python3 replay_forest.py "$TREE" "$LEAN" receipts --jobs 1
```

The reproducible leaf theorem takes exactly the DIMACS input clauses in their original order, interpreted over an arbitrary proposition-valued variable assignment, and proves `False`. Each independent `receipts/n*.json` identifies the exact input hashes, generated Lean source, command, exit code, stderr and axiom report. Receipt coverage is per leaf. The checked input clauses still need to be derived from the coloring hypotheses to prove the original reduction. `Leaf39.lean` is the first complete generated example.
