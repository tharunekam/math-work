# Correct the product binder in the 8191 candidate

The attempted equality for the nine-element fixed support fails in pinned Lean 4.33.1.
With the original source, `decide +kernel` refutes `core_numerator`.
For the prescribed core, the parsed left side is 408490940541387796.
The intended product of successors is 816837093822038016.

The balance field, the core numerator, and the auxiliary numerator equation all require
parentheses around the summand in the product binder: `∏ p ∈ s, (p+1)`.
These are changes to the candidate; the registered H1 proposition and its parent remain canonical.
The finite-support no-duplicates proof also has two unused fallback tactics.
The direct proof is `exact (outside n).nodup_toList`.

The original source SHA-256 is dacc029911815539c9b90902f82c63c11854f569ec1dca619f3489ba5859c799.
The diagnostic comes from an exact candidate-body check on pinned Mathlib imports.
The historical and current local stock attempts stop earlier while building the parent.
