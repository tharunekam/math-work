# [batch] Erdős 30 finite repair of modular Sidon sets

For `Erdos30.erdos_30.R3.H2.R1.H2`, this batch adds a reduction and proves its finite repair hypothesis. For an integer Sidon set in `[0,M)`, mark the smaller difference in each pair of positive differences summing to `M`. Removing the associated upper endpoints eliminates modular collisions. The cost is bounded by the number of recorded pairs. The remaining hypothesis asks for integer rulers of sufficient density after this loss. The asymptotic density assertion and Erdős 30 remain open.

W72 authored both files. The pushed commit `6ece55d5918a401d9136e10ab5232ea1d7aff2a2` has parent `4b92c93980b3ac553888b68c30f12eabfc71ceeb` and changes exactly the reduction and child proof. Each passed the unchanged upstream `tools/check.sh` on this fork head under Lean 4.33.1, formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Both exit codes were zero.

[Exact fork-head checker](https://github.com/tharunekam/math-work/actions/runs/47490340437/job/145581392699) · [Clean-base checker transcripts and proof digests](https://github.com/tharunekam/math-work/blob/bbd30800539b1cbf9295ca7b16918c1ffffbd4fc/research/math-fleet/workers/w72/verification/47489455601/receipt.json)

[Archived fork-head commands, versions, raw verdicts and source digests](https://github.com/tharunekam/math-work/blob/3689138b3238b6c4f69f243c57c1a2e36eae8ea1/research/math-fleet/workers/w72/verification/47490340437/receipt.json)
