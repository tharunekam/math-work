This batch concerns `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R2.H1`, a finite statement about the signs of triples on 16 ordered points.

The reduction splits on the signs of `(2,3,4)` and `(10,11,12)`. Its four hypotheses correspond to the four possible assignments. The second file proves H3, where the first sign is true and the second is false. It translates the geometric alternatives into finite clauses and uses a Lean-checked unit-propagation certificate to exclude a counterexample. H1, H2, and H4 remain open in this batch.

| File | Stock checker | Exact source (Git blob) |
| --- | --- | --- |
| Four-case reduction | [accepted, exit 0](https://github.com/tharunekam/math-work/actions/runs/47505745195/job/145629503309) | `93037afbd6ba1cc74bfe7ab82ed2269b5133abd1` |
| H3 proof | [accepted, exit 0](https://github.com/tharunekam/math-work/actions/runs/47508679096/job/145638702278) | `949eb940fb7425b3d0ae38d5492bc46b78e524b3` |

Both checks used Lean 4.33.1, Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Both audits list only `propext`, `Classical.choice`, and `Quot.sound`. The H3 check imported this exact reduction. The canonical prerequisite is `reductions/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H3.R2.lean`, Git blob `3462c696acc98632d11eea31cf014a0d1b1068fb`.
