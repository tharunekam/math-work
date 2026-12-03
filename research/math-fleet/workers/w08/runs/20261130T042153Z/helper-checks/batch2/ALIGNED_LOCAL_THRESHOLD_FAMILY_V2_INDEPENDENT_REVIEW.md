# Independent source review: arbitrary-height aligned local family

**PASS for exact-source mathematical and offline policy review. Actual pinned compilation remains pending.**

Reviewed source: `AlignedLocalThresholdFamily.v2.lean`, SHA256 `0a291970d2aac1b86b2ee8755cad26f14fb4de645ae89f9a481d8fb03f32d73f`. Named guard: SHA256 `810d4689a9671d56a8637be8d470964342f12f51a70952a72b2549cc74c575f9`.

The public theorem and guard agree exactly. For every natural threshold B, they supply N and e at least B and 19, with the displayed modulus dividing N+1, both the 19-term window and central-binomial 23-valuations equal to e, and 2N strictly below 23^(2e).

The proof handles the zero shift explicitly and avoids reducing astronomical powers. A symbolic Euler period preserves alignment. Catalan divisibility plus the logarithmic upper bound proves the exact carry count in an arbitrary all-22 block; the unchanged checked boundary identity combines it with the finite seed. The window proof proves that only offset 12 contributes, including all positivity needed for natural subtraction and factorization of the product. The size and height inequalities complete the quantified witness.

The first 5,514 bytes exactly match the checked BoundaryCarry source. Its reused declarations are not new selections. Every new supporting lemma is private; only the final theorem and its separate named guard are selected, requiring two actual axiom reports. The unchanged adapter accepts the source/guard policy and assembles SHA256 `6dc02ecdc5efac6a64d1c1b337cea24fb0eeab16793bdec9082517bf82a1f33a`.

The sole v1-to-v2 change removes an extra hypothesis argument from the choose/log bound. Official documentation supports the corrected application and the other critical APIs; documentation is not a substitute for compiling against the pinned revision. No compiler or actual new axiom output is claimed here.

The public type proves local payment at prime 23, not payment at every large prime or full-window divisibility. Its arbitrarily large aligned endpoints do not settle the parent existential problem.
