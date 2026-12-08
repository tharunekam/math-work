# Erdős 1052 H3 handoff

The registered child is `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R2.H1.R1.H1.R1.H3`. It remains open. Session `sess-20261208-0424-f271` checked the following components on the shared research branch with Lean 4.33.1.

| Component | Checked result |
| --- | --- |
| Height | Given the registered mask bit, prime range, and power-of-two divisibility, `WitegHeight.finiteHeight` proves s ≤ 9, gives four possibilities for s ≥ 8, and gives 13313 or 15361 for s ≥ 9. Two independent builds passed. The [receipt](witeg-h3-height.json) identifies every one of the 105 named theorems and its axioms. |
| Initial product | [List cancellation](witeg-h3-initial-list.json) and the [finite-set product theorem](witeg-h3-initial-product.json) passed. Applying the latter directly to the registered hypotheses is a separate [hosted check](https://github.com/tharunekam/math-work/actions/runs/47995954915). The interrupted local build last reported module 30 of 291. |
| Candidate coverage | The [slab and subset proofs](witeg-h3-slab.json) cover admissible donors with the stipulated decomposition and propagate divisibility to the next state. [Modular powering and Fermat filters](witeg-h3-prime-filter.json) retain genuine primes satisfying the saturated-prime tests. |
| Donor bounds | [Six-slab coverage](witeg-h3-six-slabs.json) proves the full per-tag lower bound in both the large-factor and represented-decomposition cases. The [product bound](witeg-h3-refined-tag-mass.json) uses a valid assignment of donors to these tags or future primes. |
| Terminal bounds | The [geometric sums](witeg-h3-smooth-tail.json) bound the three omitted regions, including the parity refinement. The [terminal product theorem](witeg-h3-terminal-cap.json) bounds the product when the omitted terminals' reciprocal costs sum to at most the certified budget. |
| Pruning | From the actual unitary-perfect product balance and bounds on the remaining factors, the [state interval](witeg-h3-pruning.json) proves that the processed ratio must stay strictly below the target and the upper estimate must reach it. It includes the exact target and repeated-prime multiplier. |

For the finite search, the [independent replay](witeg-h3-finite-replay.json) matched the published counts for all 922 excluded bases, visiting 473,462 states with zero unresolved branches. The original search, exclusions, and data are [witeg4’s work](https://github.com/witeg4/open-math-agents/tree/034fdec6eba2c93598a0d676314e1681242430b4/research/erdos1052-cross-suppliers).

To finish H3, derive the donor assignment and terminal exponent coverage from the genuine residual-state invariant. Use both bounds with the exact balance at each state. Certify the exhaustive children and pruning of every tree in Lean, then identify the surviving prime ranks with the registered bit mask. The original arithmetic replay and the supporting proofs leave this implication open. No upstream submission was made for H3.
