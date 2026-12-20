# Literal-coordinate diagnostic for the first failing envelope shard

Original run 47716951976 (artifact 16035671611, SHA256 54f65eba0c460327120524c3e3d1315d6dd146f26a6469625121c94d00686ae0) failed all 12 certificate elaborations in EnvelopeOrders100, after the integer replay and helper/base modules passed. The Decidable instance was stuck, not reduced to false. This pilot isolates the two dynamic expressions: cyclic sorting/translation and gainAt's Finset membership. It supplies exact literal marks and checks the same trusted order_of_certificate theorem with the explicit gain; a separate norm_num step restores the original conclusion. The existing 930-row corpus and full interval statements are untouched.

The 12 reconstructed rows passed all 67486 unordered-sum and 66220 positive-difference checks in code-mode; the workflow independently reconstructs the literal data from the original source and checks the same counts using sorted adjacent comparisons in Python. No native_decide, axiom change or relaxed warning gate. This is a diagnostic candidate, not an accepted Lean repair. If it passes, apply the same representation change to the full renderer and regenerate its exact hash manifest. If it fails, isolate the remaining Boolean row reduction rather than suppressing it.

Existing W866 owner retains integration and root custody. No publication requested.
