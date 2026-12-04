# H1 candidate v2 — bounded exponent 15682

The proof source is `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R3.H1.R1.H2.R1.H1.lean`. The original
pinned upstream static checker accepts it as the exact open H1 step with
no errors. SHA-256 `552563c2a5f9d3b62f95531c38c10bb7cb08e8f88d8d56d24052f52dc6bbf8e0`; Git
blob `8051d57f78017acee440ffdb93f5b04b6ac73cf2`. This result does not
establish a clean Lean build, official submission or upstream merge.

This version makes three component-local repairs and preserves every other
source byte from v1. The actual hosted scalar diagnostics showed that
`norm_num` simplified a multiplied equality into a disjunction, making it
unusable by the final arithmetic tactic. Scalar V2 first normalizes the
unmultiplied equality, then constructs the required multiplied equality and
uses two exact linear combinations, with coefficients 64/25 and 64/125.
The same residuals independently compile as generic rational equalities in
Lean core, with only standard axioms (see scalar-residuals-core-receipt.json).

The actual tail diagnostic identified a nested tactic semicolon: `linarith`
ran inside a completed inner proof, leaving the outer lower bound unsolved.
Tail V2 directly applies `le_add_of_nonneg_right`. Bridge V2 makes the same
repair to its identical term. This matching bridge change is based on the
documented tail error, not a claimed compiler verdict on the bridge.

The real hosted forest partition passed all 23 declarations and both fixed
public type guards in run 47437625840, artifact 15897370255. The conditional
gap interface also passed; the full source instead uses the unconditional
compact gap, and acceptance of that complete proof remains an independent
obligation. V1 remains unmodified, including its complete source index.

Rebuild from the workspace with
`python3 -I w35-work/final-forest-v2/package_v2.py`, then
`python3 -I w35-work/final-forest-v2/assemble.py`.
`revisions.json` pins the predecessor and the three corrected components;
`inputs.json` pins every raw input; `assembly.json` pins normalized contributions.
The versioned diagnostic mapper renders either the complete mapping or specific
official, normalized source lines: `python3 -I w35-work/final-forest-v2/map_diagnostic.py 1920`.
The actual static gate and resulting JSON are preserved by lint_candidate.py and
lint-receipt.json, using nine ancestor files verified against the pinned Git tree.
