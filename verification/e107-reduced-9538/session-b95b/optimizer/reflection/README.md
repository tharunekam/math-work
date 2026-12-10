# Verified Boolean clause-list reflection

The exact ReflectionCore.lean combines the recovered fast-arithmetic core with clauseListEq_sound. Pinned Lean 4.33.1 strict compilation and standalone leanchecker both passed; receipt.json records source/object hashes, complete compiler output, and exact runtime release verification. Only propext and Quot.sound appear in the audited declarations.

This is a generic soundness component. The 9,538-row canonical equality, all 990 numerical cases, and the registered target remain unverified until the hosted stock checker accepts the complete candidate. The local executor disconnected after the fresh component receipt and final source fingerprint were captured; the later diagnostic source upload did not complete and no later diagnostic pass is claimed.
