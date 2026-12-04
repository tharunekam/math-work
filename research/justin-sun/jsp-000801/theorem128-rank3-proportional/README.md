# All-height proportional-triple rank-three exclusion

**Theorem.** Let O be a finite set of distinct positive odd integers with dissociated dimension six, and let B be a dissociated six-element subset of O. Suppose the rational span R of integer rows c in [-3,3]^6 satisfying c·B=0 has rank exactly three, and two independent such rows are supported on the same three coordinates. Then |O| ≤ 37.

See [METHOD.md](METHOD.md) for the reduction and the [PR135 proof](../theorem128-rank3-triple/README.md) for the specialization-safe hypergraph argument. The cross-product inventory is exhaustive at arbitrary height. The quotient directions and all short-row tests are exact integer arithmetic. A seven-point dissociated subset would contradict the assumed dimension. The graph and hypergraph search rules are necessary for any 32 exterior labels, irrespective of specialization. Hence an exhaustive no-hit verdict bounds the cardinality by 6+31.

## Verified results

All 20 primitive odd weight triples, 8,257 normalized quotient patterns, 399 degenerate patterns, 7,858 nondegenerate patterns excluded; zero survivors. The two implementations agree on all per-case vertex counts, compatible-triple counts, forbidden-triple counts, and feasibility verdicts. Total compatible triples: 592,560,117; forbidden triples: 127,629,833.

The [first hosted run](https://github.com/tharunekam/math-work/actions/runs/47329519016) was cancelled after sixteen completed family comparisons. Its per-family completed logs are preserved in PARTIAL-RECEIPT.json (not a successful whole-run verdict). The [four remaining jobs](https://github.com/tharunekam/math-work/actions/runs/47348805736) all passed independently. The complete RECEIPT.json combines their exact inventories and generated-source/output hashes. The source generator is byte-identical at the two source commits used. All hosted computations use GNU C++ 15.2.0 and Python 3.14.4. A third inventory check, using subset-sum uniqueness and exact Gram determinants, independently returned the same twenty triples with Python 3.13.5.

## Reproduction

`python3 verify_inventory.py`; `python3 check_inventory_gram.py`; `python3 replay.py`. For bounded replay use one `--weights a b c` per family or run families separately. The reference sources are pinned by SHA-256 in replay.py.

## Scope and review

The proof is computer-assisted, not an end-to-end Lean certificate. The scalar and explicit-tuple implementations use different pivots and search algorithms but were authored in the same research lineage. This continuation checked the covering reduction, parity and sign normalization, exact packed-digit bound, and exhaustive graph/hypergraph branching; it does not substitute for a separate mathematical reviewer. Other rank-three spaces (without two independent short rows on three coordinates), ranks four and five, and the full n=128 and universal problems remain open. No prize submission or external acceptance is claimed.
